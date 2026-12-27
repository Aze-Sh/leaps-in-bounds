import Check310
import OnTen310
import Final310
import Bound13
open Finset Z R2
namespace D310
set_option maxHeartbeats 650000
set_option maxRecDepth 16000
variable {A : M} {i j : P}


/-- These three numerical bounds are the remaining external projection tests. -/
structure LocalCaps (A : M) : Prop where
  ten : ∀ i, d A i=10 → cost A i≤107
  eleven : ∀ i, d A i=11 → (∀ j∈row A i,8≤d (tr A) j) → cost A i≤112
  twelve : ∀ i, d A i=12 → cost A i≤118

def Certificates : Prop := ∀ A : M, Free A → total A=311 → LocalCaps A

theorem basic (f : Free A) (tab : LocalCaps A) : Basic A := by
  intro i p
  by_cases low : d A i≤9
  · have v := smallK (packRow A f i) low
    rw [show (univ.erase i).card=27 by simp] at v
    change 3*cost A i ≤ (d A i).choose 3+27*8 at v
    rw [cap,if_pos low]
    omega
  by_cases c : d A i=10
  · rw [c];exact tab.ten _ c
  by_cases e : d A i=11
  · rw [e];exact tab.eleven _ e (p e)
  by_cases z : d A i=12
  · rw [z];exact tab.twelve _ z
  obtain ⟨X,I,B,h,sz,hi,wt,_⟩ := G28.tag A f i
  have r := grow h (u:=126) (show 13≤X.card by omega) (by
    intro Y D pk y
    have a := K13.general pk y
    rw [hi] at a
    exact a)
  rw [sz,wt] at r
  rw [cap,if_neg low,if_neg c,if_neg e,if_neg z]
  omega

theorem stop (cert : Certificates) (f : Free A) (m : total A=311) : False :=
  impossible checked f m (basic f (cert _ f m))
    (basic (trFree f) (cert _ (trFree f) ((trTotal A).trans m))) (onTen f) (onTen (trFree f))

/-- Public formulation, parametrized solely by the three projection tests. -/
theorem force (cert : Certificates) (M : Fin 28 → Fin 28 → Bool)
    (many : 311 ≤ (univ.filter fun p : Fin 28 × Fin 28 => M p.1 p.2=true).card) :
    ∃ R C : Finset (Fin 28), R.card=3 ∧ C.card=3 ∧
      ∀ i ∈ R, ∀ j ∈ C,M i j=true := by
  obtain ⟨T,sub,t⟩ := exists_subset_card_eq many
  let A : Mat 28 := fun i j => decide ((i,j)∈T)
  have m : total A=311 := by
    have w : (univ.filter fun p : Fin 28 × Fin 28 => A p.1 p.2=true)=T := by
      ext p;simp [A]
    have z := congrArg card w
    rw [t] at z
    simp only [card_filter,Fintype.sum_prod_type] at z
    unfold total weight row
    simp only [card_filter]
    exact z
  by_contra no
  refine stop cert ?_ m
  intro r c hr hc
  by_contra! all
  apply no
  refine ⟨univ.image r,univ.image c,?_,?_,?_⟩
  · rw [card_image_of_injective _ hr];simp
  · rw [card_image_of_injective _ hc];simp
  intro i mi j mj
  obtain ⟨x,_,rfl⟩ := mem_image.mp mi
  obtain ⟨y,_,rfl⟩ := mem_image.mp mj
  have v : (r x,c y)∈T := of_decide_eq_true (show A (r x) (c y)=true by simpa using all x y)
  exact (mem_filter.mp (sub v)).2
#check force
#print axioms force
end D310
