import Independent
open Finset
namespace Fast
open F5
set_option maxHeartbeats 1200000

def follow (n p : ℕ) (s : Bucket) : Bucket → ℕ → Bool
| [], _ => true
| a::as, z => (s[z &&& 31]?).any (moved n p a) && follow n p s as (z >>> 5)

def patch (n : ℕ) (s : Bucket) (cat : Bins) (p q j id : ℕ) :=
  goodPerm n p q && (cat[j]?).any (fun (t : Bucket) => follow n p s t id)

theorem followAll {n p z : ℕ} {s t : Bucket} (c : follow n p s t z)
    (y) (hy : y ∈ t) : (s.any (moved n p y)) = true := by
  induction t generalizing z with
  | nil => simp at hy
  | cons a as ih =>
    rw [follow,Bool.and_eq_true] at c
    rcases List.mem_cons.mp hy with rfl|m
    · cases e : s[z &&& 31]? with
      | none => simp [e] at c
      | some w =>
        exact List.any_eq_true.mpr ⟨w,List.mem_of_getElem? e,by simpa [e] using c.1⟩
    exact ih c.2 m
theorem usePatch {n p q j id : ℕ} {s : Bucket} {cat : Bins} {S : Finset V}
    {f : Fin n → V} {F : Family} (hf : Labels S f) (v : already f F s)
    (c : patch n s cat p q j id) : Listed n S F cat := by
  rw [patch,Bool.and_eq_true] at c
  apply moveOk hf v (w:=(p,q,j))
  simp only [checkMove,Bool.and_eq_true,c.1,true_and]
  cases e : cat[j]? with
  | none => simp [e] at c
  | some t =>
    have l : follow n p s t id := by simpa [e] using c.2
    exact List.all_eq_true.mpr (followAll l)

inductive TreeQ where
| z
| c (bins : Bins)
| w (p q j id : ℕ)
| b (x : ℕ) (yes no : TreeQ)

def colors (n : ℕ) (C : Bins) :=
  C.all fun H => H.all fun x => H.all fun y => !(pass n x y)
def qOK (n : ℕ) (cat : Bins) (s p : Bucket) (k : ℕ) : TreeQ → Bool
| .z => decide (p.length < k)
| .c a => decide (a.length < k) && colors n a && p.all (fun x => a.any (fun H => H.contains x))
| .w u v j id => patch n s cat u v j id
| .b x y z => qOK n cat (x::s) (p.filter (pass n x)) (k-1) y &&
      qOK n cat s (p.filter (· != x)) k z

variable {n k : ℕ} {S : Finset V} {f : Fin n → V} {F Q : Family} {s p : Bucket} {cat : Bins}
theorem qSound (hf : Labels S f) (T : TreeQ)
    (ap : apart Q) (sub : Q ⊆ F) (e : Q.card=k)
    (v : already f F s) (r : room f Q p)
    (test : qOK n cat s p k T) : Listed n S F cat := by
  induction T generalizing Q s p k with
  | z =>
    have u : Q ⊆ (p.map (rel f)).toFinset := fun x hx =>
      List.mem_toFinset.mpr (List.mem_map.mpr (r x hx))
    have a := (card_le_card u).trans (List.toFinset_card_le _)
    rw [List.length_map,e] at a
    exact False.elim (a.not_gt (of_decide_eq_true test))
  | c a =>
    simp only [qOK,Bool.and_eq_true,decide_eq_true_eq] at test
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
  | w u w j id => exact usePatch hf v (p:=u) (q:=w) (j:=j) (id:=id) test
  | b x y z ih jh =>
    rw [qOK,Bool.and_eq_true] at test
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
end Fast
