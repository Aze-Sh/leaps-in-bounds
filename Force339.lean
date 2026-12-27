import Combine339
open Finset Z R2
namespace Span
set_option maxHeartbeats 2500000
theorem force (l : LeftCases) (r : RightCases)
    (M : Fin 29 → Fin 30 → Bool)
    (many : 339 ≤ (univ.filter fun p : Fin 29 × Fin 30 => M p.1 p.2=true).card) :
    ∃ R : Finset (Fin 29), ∃ C : Finset (Fin 30), R.card=3 ∧ C.card=3 ∧
      ∀ i ∈ R, ∀ j ∈ C,M i j=true := by
  obtain ⟨S,sub,c⟩ := exists_subset_card_eq many
  let h := fun p : Fin 29 × Fin 30 => (p.1.castSucc,p.2)
  have inj : Function.Injective h := by
    intro x y e
    obtain ⟨a,b⟩ : x.1.castSucc=y.1.castSucc ∧ x.2=y.2 := Prod.mk.inj e
    exact Prod.ext ((Fin.castSucc_injective _) a) b
  let P := S.image h
  let A : Mat30 := fun i j => decide ((i,j) ∈ P)
  have mass : total A=339 := by
    have w : (univ.filter fun p : Fin 30 × Fin 30 => A p.1 p.2=true)=P := by
      ext p; simp [A]
    have val := congrArg card w
    rw [show P.card=339 from (card_image_of_injective S inj).trans c] at val
    simp only [card_filter,Fintype.sum_prod_type] at val
    unfold total weight row
    simp only [card_filter]
    exact val
  have inc (i j) (e : A i j=true) : ∃ x : Fin 29, x.castSucc=i ∧ M x j=true := by
    obtain ⟨⟨x,y⟩,m,q⟩ := mem_image.mp (show (i,j) ∈ P from of_decide_eq_true e)
    obtain ⟨a,b⟩ : x.castSucc=i ∧ y=j := Prod.mk.inj q
    subst y
    exact ⟨x,a,(mem_filter.mp (sub m)).2⟩
  have blank : Blank A := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j mj
    obtain ⟨x,a,_⟩ := inc _ _ (mem_filter.mp mj).2
    exact Fin.castSucc_ne_last x a
  by_contra no
  apply stop l r _ mass blank
  intro i j hi hj
  by_contra! all
  have one (p q) : ∃ x : Fin 29, x.castSucc=i p ∧ M x (j q)=true :=
    inc _ _ (by simpa using all p q)
  choose a ha correct using one
  let f := fun p => a p 0
  have e (p) : (f p).castSucc=i p := ha p 0
  have fi : Function.Injective f := by
    intro x y eq
    exact hi ((e x).symm.trans ((congrArg Fin.castSucc eq).trans (e y)))
  apply no
  refine ⟨univ.image f,univ.image j,?_,?_,?_⟩
  · rw [card_image_of_injective _ fi];simp
  · rw [card_image_of_injective _ hj];simp
  intro u mu v mv
  obtain ⟨s,_,rfl⟩ := mem_image.mp mu
  obtain ⟨t,_,rfl⟩ := mem_image.mp mv
  have eq : f s = a s t := Fin.castSucc_injective _ ((e s).trans (ha s t).symm)
  rw [eq]
  exact correct s t
#print axioms force
end Span
