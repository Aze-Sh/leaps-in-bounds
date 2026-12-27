import Steps
open Finset
namespace Z
structure High (F Q : Family) : Prop where
  a : Apart F
  b : Apart Q
  c : ∀ x ∈ Q, ∀ y ∈ F, (x ∩ y).card ≤ 2
  p : ∀ x ∈ F, x.card=5
  q : ∀ x ∈ Q, x.card=4
  lo : 5 = F.card
  hi : 24 ≤ Q.card
  hit : ∀ x : V, ∃ y ∈ Q, x ∈ y

def HighClosed (s : List ℕ) := ∀ (F Q : Family), High F Q →
  ∀ f : V → V, Function.Injective f → (∀ x ∈ s, R f x ∈ F) → False

theorem stop5 (s : List ℕ) (t : Tree) (flag : Fin 11)
    (h : verify (cand 4 s) 23 t = true ∨ (cand 4 s).all (fun z => !(bits z flag.val)) = true) : HighClosed s := by
  intro F Q bad f hf ss
  have cQ : Fits Q f (cand 4 s) := by
      intro u hu
      obtain ⟨x,hx,e⟩ := label hf (bad.q u hu)
      exact ⟨x,List.mem_filter.mpr ⟨hx,List.all_eq_true.mpr fun y hy =>
          (okR hf x y).mpr (by rw [e]; exact bad.c _ hu _ (ss y hy))⟩, e⟩

  rcases h with l|l
  · have := cert hf t bad.b cQ l
    have := bad.hi
    omega
  obtain ⟨y,hy,b⟩ := bad.hit (f flag)
  obtain ⟨z,hz,rfl⟩ := cQ _ hy
  have c := List.all_eq_true.mp l z hz
  have e : flag ∈ D z := by simpa [R,mem_image,hf.eq_iff] using b
  simp [D] at e
  simp [e] at c
theorem relay (s : List ℕ) (c : List (List ℕ)) (W : List Witness)
    (hc : ∀ a ∈ c, HighClosed a)
    (exts : links s c (cand 5 s) W)
    (lt : s.length < 5) :
    HighClosed s := by
  intro F Q bad f hf ss
  have le : ¬ F.card ≤ s.length := by have := bad.lo; omega
  have small : (s.map (R f)).toFinset.card < F.card := by
    have b := List.toFinset_card_le (s.map (R f))
    rw [List.length_map] at b; omega
  obtain ⟨u,hu,ne⟩ := exists_mem_notMem_of_card_lt_card small
  obtain ⟨x,mem,e⟩ := label hf (bad.p u hu)
  have cm : x ∈ cand 5 s := List.mem_filter.mpr ⟨mem,List.all_eq_true.mpr (by
    intro y hy
    rw [okR hf,e]
    exact bad.a _ hu _ (ss y hy) (fun en => ne (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨y,hy,en.symm⟩))))⟩
  obtain ⟨⟨p,q,j⟩,li⟩ := allLinks exts x cm
  simp only [link,Bool.and_eq_true] at li
  cases hget : c[j]? with
  | none => simp [hget] at li
  | some v =>
    rw [hget] at li
    apply hc _ (List.mem_of_getElem? hget) F Q bad (f ∘ πm p) (hf.comp (permInj li.1))
    intro y hy
    obtain ⟨z,hz,ez⟩ := List.any_eq_true.mp (List.all_eq_true.mp (show
      v.all (fun y => (x::s).any (chk p y)) = true from li.2) _ hy)
    rw [R, ← image_image,renameD li.1 ez]
    rcases List.mem_cons.mp hz with rfl|mz
    · change R f z ∈ F; rw [e]; exact hu
    · exact ss _ mz
end Z
