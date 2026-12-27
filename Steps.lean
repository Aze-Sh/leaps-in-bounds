import Cover
open Finset
namespace Z
structure Bad (F Q : Family) : Prop where
  a : Apart F
  b : Apart Q
  c : ∀ x ∈ Q, ∀ y ∈ F, (x ∩ y).card ≤ 2
  p : ∀ x ∈ F, x.card=5
  q : ∀ x ∈ Q, x.card=4
  lo : 6 ≤ F.card
  hi : 33 ≤ 2*F.card+Q.card

def Closed (s : List ℕ) := ∀ (F Q : Family), Bad F Q →
  ∀ f : V → V, Function.Injective f → (∀ x ∈ s, R f x ∈ F) → False
abbrev Witness := ℕ × ℕ × ℕ

def link (s : List ℕ) (c : List (List ℕ)) (x : ℕ) (w : Witness) : Bool :=
  let p := w.1
  let q := w.2.1
  let j := w.2.2
  invTest p q && (c[j]?).any (fun t => t.all (fun y => (x::s).any (chk p y)))
def links (s : List ℕ) (c : List (List ℕ)) : List ℕ → List Witness → Bool
  | [], _ => true
  | _, [] => false
  | x::xs, w::ws => link s c x w && links s c xs ws

theorem allLinks {s : List ℕ} {c : List (List ℕ)} {l : List ℕ} {w : List Witness}
    (h : links s c l w) (x) (mem : x ∈ l) : ∃ u, link s c x u = true := by
  induction l generalizing w with
  | nil => simp at mem
  | cons a l ih =>
    cases w with
    | nil => simp [links] at h
    | cons u w =>
      rw [links,Bool.and_eq_true] at h
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨u,h.1⟩
      · exact ih h.2 m

theorem step (s : List ℕ) (c : List (List ℕ)) (W : List Witness) (t : Tree)
    (hc : ∀ a ∈ c, Closed a)
    (exts : links s c (cand 5 s) W)
    (cover : s.length < 6 ∨ (s.length ≤ 16 ∧ verify (cand 4 s) (32-2*s.length) t)) :
    Closed s := by
  intro F Q bad f hf ss
  by_cases le : F.card ≤ s.length
  · have cQ : Fits Q f (cand 4 s) := by
      intro u hu
      obtain ⟨x,hx,e⟩ := label hf (bad.q u hu)
      exact ⟨x,List.mem_filter.mpr ⟨hx,List.all_eq_true.mpr fun y hy =>
          (okR hf x y).mpr (by rw [e]; exact bad.c _ hu _ (ss y hy))⟩, e⟩
    have l := bad.lo
    have u := bad.hi
    rcases cover with z | ⟨z,k⟩
    · omega
    have := cert hf t bad.b cQ k
    omega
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
