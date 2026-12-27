import Perm5
open Finset Z R2
namespace F5
set_option maxHeartbeats 1200000

inductive Search where
| z
| c (bins : Bins)
| w (p q j : ℕ)
| b (x : ℕ) (yes no : Search)

def colors (n : ℕ) (C : Bins) :=
  C.all fun H => H.all fun x => H.all fun y => !(pass n x y)
def searchOK (n : ℕ) (cat : Bins) (s p : Bucket) (k : ℕ) : Search → Bool
| .z => decide (p.length < k)
| .c a => decide (a.length < k) && colors n a && p.all (fun x => a.any (fun H => H.contains x))
| .w u v j => checkMove n s cat (u,v,j)
| .b x y z => searchOK n cat (x::s) (p.filter (pass n x)) (k-1) y &&
      searchOK n cat s (p.filter (· != x)) k z

variable {n k : ℕ} {S : Finset V} {f : Fin n → V} {F Q : Family} {s p : Bucket} {cat : Bins}
theorem searchSound (hf : Labels S f) (T : Search)
    (ap : apart Q) (sub : Q ⊆ F) (e : Q.card=k)
    (v : already f F s) (r : room f Q p)
    (test : searchOK n cat s p k T) : Listed n S F cat := by
  induction T generalizing Q s p k with
  | z =>
    have u : Q ⊆ (p.map (rel f)).toFinset := fun x hx =>
      List.mem_toFinset.mpr (List.mem_map.mpr (r x hx))
    have a := (card_le_card u).trans (List.toFinset_card_le _)
    rw [List.length_map,e] at a
    exact False.elim (a.not_gt (of_decide_eq_true test))
  | c a =>
    simp only [searchOK,Bool.and_eq_true,decide_eq_true_eq] at test
    have h (x) (mx : x ∈ Q) : ∃ L ∈ a.toFinset, ∃ y ∈ L, rel f y = x := by
      obtain ⟨y,my,ey⟩ := r x mx
      obtain ⟨b,mb,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp test.2 y my)
      exact ⟨b,List.mem_toFinset.mpr mb,y,List.contains_iff.mp hit,ey⟩
    choose! g hg es using h
    have small : Q.card ≤ a.toFinset.card := by
      apply card_le_card_of_injOn g hg
      intro x mx y my eq
      by_contra ne
      obtain ⟨i,mi,ei⟩ := es x mx
      obtain ⟨j,mj,ej⟩ := es y my
      rw [← eq] at mj
      have b := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp test.1.2 _
        (List.mem_toFinset.mp (hg x mx))) i mi) j mj
      have q := (passOk hf.1 i j).mpr (by rw [ei,ej]; exact ap _ mx _ my ne)
      simp [q] at b
    exact False.elim ((small.trans a.toFinset_card_le).not_gt (by rw [e];exact test.1.1))
  | w u w j => exact moveOk hf v (w:=(u,w,j)) test
  | b x y z ih jh =>
    rw [searchOK,Bool.and_eq_true] at test
    by_cases a : rel f x ∈ Q
    · refine ih (Q:=Q.erase (rel f x))
        (fun u hu w hw => ap u (mem_erase.mp hu).2 w (mem_erase.mp hw).2)
        ((erase_subset _ _).trans sub) (by rw [card_erase_of_mem a,e]) ?_ ?_ test.1
      · intro t mt
        rcases List.mem_cons.mp mt with rfl|m
        · exact sub a
        exact v _ m
      · intro u mu
        obtain ⟨ne,m⟩ := mem_erase.mp mu
        obtain ⟨w,mw,eq⟩ := r u m
        exact ⟨w,List.mem_filter.mpr ⟨mw,(passOk hf.1 x w).mpr (by rw [eq];exact ap _ a _ m ne.symm)⟩,eq⟩
    · apply jh ap sub e v _ test.2
      intro u mu
      obtain ⟨y,my,ey⟩ := r u mu
      have ne : y ≠ x := by rintro rfl; rw [ey] at a; contradiction
      exact ⟨y,List.mem_filter.mpr ⟨my,by simp [ne]⟩,ey⟩
end F5
