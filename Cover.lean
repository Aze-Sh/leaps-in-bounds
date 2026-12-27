import Encoding
open Finset
namespace Z
abbrev Family := Finset (Finset V)
def Apart (Q : Family) := ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → (u ∩ v).card ≤ 2
def R (f : V → V) (x : ℕ) := (D x).image f
def Fits (Q : Family) (f : V → V) (s : List ℕ) :=
  ∀ u ∈ Q, ∃ x ∈ s, R f x = u
theorem okR {f : V → V} (hj : Function.Injective f) (x y : ℕ) :
    ok x y = true ↔ (R f x ∩ R f y).card ≤ 2 := by
  unfold R
  rw [← image_inter _ _ hj,card_image_of_injective _ hj,okD]
theorem label {f : V → V} (hj : Function.Injective f) {k : ℕ} {u : Finset V}
    (size : u.card=k) : ∃ x ∈ pool k, R f x = u := by
  let g := Equiv.ofBijective f ⟨hj,Finite.surjective_of_injective hj⟩
  obtain ⟨x,l,h⟩ := encode (u.image g.symm)
  have p : R f x = u := by
    change image g (D x) = _
    rw [h,image_image]; simp
  have c := congrArg Finset.card p
  rw [R,card_image_of_injective _ hj,pcD,size] at c
  exact ⟨x,by simp [pool,l,c],p⟩

inductive Tree where
  | leaf (c : List (List ℕ))
  | fork (x : ℕ) (yes no : Tree)
def coloring (C : List (List ℕ)) :=
  C.all fun a => a.all fun i => a.all fun j => !(ok i j)
def verify (s : List ℕ) (k : ℕ) : Tree → Bool
  | .leaf c => c.length ≤ k && coloring c && s.all (fun i => c.any (fun a => a.contains i))
  | .fork x y n => 0 < k && verify (s.filter (ok x)) (k-1) y &&
      verify (s.filter (· != x)) k n
theorem cert {f : V → V} (hj : Function.Injective f) (T : Tree)
    {s : List ℕ} {Q : Family} {k : ℕ} (ap : Apart Q) (cov : Fits Q f s)
    (t : verify s k T = true) : Q.card ≤ k := by
  induction T generalizing Q s k with
  | leaf c =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at t
    have h : ∀ u ∈ Q, ∃ a ∈ c.toFinset, ∃ x ∈ a, R f x = u := by
      intro u hu
      obtain ⟨i,hi,ui⟩ := cov u hu
      obtain ⟨a,ha,ia⟩ := List.any_eq_true.mp (List.all_eq_true.mp t.2 i hi)
      exact ⟨a,List.mem_toFinset.mpr ha,i,by simpa using ia,ui⟩
    choose! g h1 h2 using h
    have b : Q.card ≤ c.toFinset.card := by
      apply card_le_card_of_injOn g h1
      intro u hu v hv e
      obtain ⟨i,hi,ui⟩ := h2 u hu
      obtain ⟨j,hj',vj⟩ := h2 v hv
      rw [← e] at hj'
      have col := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
        t.1.2 _ (List.mem_toFinset.mp (h1 u hu))) _ hi) _ hj'
      by_contra ne
      have r := (okR hj i j).mpr (by rw [ui,vj];exact ap u hu v hv ne)
      simp [r] at col
    exact b.trans ((List.toFinset_card_le c).trans t.1.1)
  | fork x y n ih jh =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at t
    by_cases mem : R f x ∈ Q
    · have h := ih (Q:=Q.erase (R f x))
        (fun a ha b hb => ap a (mem_erase.mp ha).2 b (mem_erase.mp hb).2)
        (by
          intro u hu
          obtain ⟨ne,m⟩ := mem_erase.mp hu
          obtain ⟨a,ha,e⟩ := cov u m
          exact ⟨a,List.mem_filter.mpr ⟨ha,(okR hj x a).mpr (by rw [e];exact ap _ mem _ m ne.symm)⟩,e⟩) t.1.2
      rw [card_erase_of_mem mem] at h
      omega
    · apply jh ap _ t.2
      intro u hu
      obtain ⟨i,hi,ui⟩ := cov _ hu
      have ne : i ≠ x := by rintro rfl; rw [ui] at mem; contradiction
      exact ⟨i,List.mem_filter.mpr ⟨hi,by simp [ne]⟩,ui⟩
end Z
