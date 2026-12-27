import Base329
import Justify329
import Profile116
import CoverPartial29
open Finset Z R2 Span
namespace Finite329
set_option maxHeartbeats 4700000
set_option maxRecDepth 64000

def Clear (db : Cov29.Vault) : Prop :=
  ∀ k, Span.Limit29 11 2 (Cov29.tile (db k))

theorem one {p : M329.Instance} {n m u : ℕ} (lst : M329.complete p)
    (ok : M329.Finished p n m) (eq : Cov29.tile u=p.rows) :
    Clear (Cov29.page u) := by
  intro k
  rw [Cov29.page,eq]
  exact M329.excludeClosed lst ok
theorem together {x y : Cov29.Vault} (l : Clear x) (r : Clear y) :
    Clear (Cov29.merge x y) := by
  intro k
  rw [Cov29.merge]
  split
  · apply l
  apply r

theorem rule (family : Cov29.CompletedFour Cov29.fullDB)
    (ordinary : Clear Cov29.fullDB) (special : Span.Limit29 11 2 Shape29.special) :
    Test116 := by
  intro A f a b m i ne k wt lo
  obtain ⟨g,inj⟩ := G30.chooseTag (show (row A i).card ≤ 29 from k.le.trans (by decide))
  obtain ⟨I,B,h,n,z,e,l⟩ := Span.tag f a ne inj
  have hx := (card_image_of_injOn inj).trans k
  have low : ∀ x ∈ (row A i).image g,7≤load I B x := by
    intro x mx
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mx
    have := lo _ mj
    have := l _ mj
    omega
  have u0 := blankMass b i
  rw [m,k,wt] at u0
  rcases Shape29.divide h hx n (z.trans wt) low with ⟨_,_,sh⟩|ex
  · obtain ⟨t,mt,p⟩ := Cov29.ordinary family h hx n low sh
    rw [e] at p
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mt
    have val := ordinary j A f a b i ne k g inj p
    omega
  rw [e] at ex
  have val := special A f a b i ne k g inj ex
  omega

theorem force (test : Test116) (M : Fin 29 → Fin 29 → Bool)
    (many : 329 ≤ (univ.filter fun p : Fin 29 × Fin 29 => M p.1 p.2=true).card) :
    ∃ R C : Finset (Fin 29), R.card=3 ∧ C.card=3 ∧ ∀ i∈R,∀ j∈C,M i j=true := by
  obtain ⟨S,sub,c⟩ := exists_subset_card_eq many
  let h := fun p : Fin 29 × Fin 29 => (p.1.castSucc,p.2.castSucc)
  have inj : Function.Injective h := by
    intro x y e
    obtain ⟨a,b⟩ : x.1.castSucc=y.1.castSucc ∧ x.2.castSucc=y.2.castSucc := Prod.mk.inj e
    exact Prod.ext ((Fin.castSucc_injective _) a) ((Fin.castSucc_injective _) b)
  let P := S.image h
  let A : Mat30 := fun i j => decide ((i,j) ∈ P)
  have mass : total A=329 := by
    have w : (univ.filter fun p : Fin 30 × Fin 30 => A p.1 p.2=true)=P := by
      ext p;simp [A]
    have val := congrArg card w
    rw [show P.card=329 from (card_image_of_injective S inj).trans c] at val
    simp only [card_filter,Fintype.sum_prod_type] at val
    unfold total weight row
    simp only [card_filter]
    exact val
  have inc (i j) (e : A i j=true) :
      ∃ x y : Fin 29, x.castSucc=i ∧ y.castSucc=j ∧ M x y=true := by
    obtain ⟨⟨x,y⟩,m,q⟩ := mem_image.mp (show (i,j) ∈ P from of_decide_eq_true e)
    obtain ⟨a,b⟩ : x.castSucc=i ∧ y.castSucc=j := Prod.mk.inj q
    exact ⟨x,y,a,b,(mem_filter.mp (sub m)).2⟩
  have blank : Blank A := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j mj
    obtain ⟨x,y,a,_⟩ := inc _ _ (mem_filter.mp mj).2
    exact Fin.castSucc_ne_last x a
  have blank2 : Blank (tr A) := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j mj
    obtain ⟨x,y,_,b,_⟩ := inc j dummy (mem_filter.mp mj).2
    exact Fin.castSucc_ne_last y b
  by_contra no
  apply Finite329.stop test _ mass blank blank2
  intro i j hi hj
  by_contra! all
  have q (r s) : ∃ x y : Fin 29, x.castSucc=i r ∧ y.castSucc=j s ∧ M x y=true :=
    inc _ _ (by simpa using all r s)
  choose x y hx hy good using q
  let rowMap := fun r => x r 0
  let colMap := fun s => y 0 s
  have rInj : Function.Injective rowMap := by
    intro v w eq
    exact hi ((hx v 0).symm.trans ((congrArg Fin.castSucc eq).trans (hx w 0)))
  have cInj : Function.Injective colMap := by
    intro v w eq
    exact hj ((hy 0 v).symm.trans ((congrArg Fin.castSucc eq).trans (hy 0 w)))
  apply no
  refine ⟨univ.image rowMap,univ.image colMap,?_,?_,?_⟩
  · rw [card_image_of_injective _ rInj];simp
  · rw [card_image_of_injective _ cInj];simp
  intro u mu v mv
  obtain ⟨r,_,rfl⟩ := mem_image.mp mu
  obtain ⟨s,_,rfl⟩ := mem_image.mp mv
  have er : rowMap r = x r s := Fin.castSucc_injective _ ((hx r 0).trans (hx r s).symm)
  have ec : colMap s = y r s := Fin.castSucc_injective _ ((hy 0 s).trans (hy r s).symm)
  rw [er,ec]
  exact good r s

theorem reduced (family : Cov29.CompletedFour Cov29.fullDB)
    (ordinary : Clear Cov29.fullDB) (special : Span.Limit29 11 2 Shape29.special)
    (M : Fin 29 → Fin 29 → Bool)
    (many : 329 ≤ (univ.filter fun p : Fin 29 × Fin 29 => M p.1 p.2=true).card) :
    ∃ R C : Finset (Fin 29), R.card=3 ∧ C.card=3 ∧ ∀ i∈R,∀ j∈C,M i j=true :=
  force (rule family ordinary special) M many

#print axioms rule
#print axioms force
#print axioms reduced
end Finite329
