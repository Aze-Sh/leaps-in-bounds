import AllRect
import Transport329
import Ten329

open Finset Z R2 Span
namespace Finite329
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
variable {A : Mat30} {i : Span.V}

theorem blankMass (a : Blank (tr A)) (i : Span.V) :
    total A ≤ d A i + cost A i + 10*(29-d A i)+extra A i (row A i) := by
  let S := row A i
  have ds : dummy ∈ Sᶜ := mem_compl.mpr (by
    intro h
    have k : i∈row (tr A) dummy := by simpa [S,row,tr] using h
    rw [show row (tr A) dummy=∅ from a] at k
    exact notMem_empty _ k)
  have t : (out A i dummy).card=0 := by
    rw [out,show row (tr A) dummy=∅ from a];simp
  have e (j : Fin 30) : (row (tr A) j).card =
      (if A i j = true then 1 else 0) + (out A i j).card := by
    by_cases u : A i j=true
    · have m : i ∈ row (tr A) j := by simp [row,tr,u]
      rw [if_pos u,out,Nat.add_comm,card_erase_add_one m]
    have m : i ∉ row (tr A) j := by simp [row,tr,u]
    rw [if_neg u,out,erase_eq_of_notMem m,zero_add]
  have E : total A = d A i + ∑ j, (out A i j).card := by
    rw [← trTotal]
    unfold total weight
    rw [sum_congr rfl (fun j _ => e j),sum_add_distrib,← card_filter]
    rfl
  have l : ((Sᶜ).erase dummy).card=29-d A i := by
    rw [card_erase_of_mem ds,card_compl,Fintype.card_fin,show S.card=d A i from rfl]
    omega
  have ub := sum_le_sum (s:=(Sᶜ).erase dummy) (f:=fun j => (out A i j).card)
      (g:=fun j => 10+((out A i j).card-10)) (by intro j _; omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,l,mul_comm _ 10] at ub
  have eq : (∑ j∈Sᶜ, (out A i j).card) ≤ 10*(29-d A i)+extra A i S := by
    unfold extra
    rw [←add_sum_erase _ _ ds,←add_sum_erase Sᶜ (fun j=>(out A i j).card-10) ds,t]
    simp only [zero_add,Nat.zero_sub]
    exact ub
  rw [E,←sum_add_sum_compl S]
  have t1 : (∑ j∈S, (out A i j).card) = cost A i := occCost A i
  rw [t1]
  change d A i+(cost A i+_) ≤ d A i+cost A i+10*(29-d A i)+extra A i S
  omega

theorem maxTwelve (f : Free A) (a : Blank A) (b : Blank (tr A)) (m : total A=329)
    (ne : i≠dummy) (k : d A i=12) : cost A i ≤ 122 := by
  obtain ⟨g,inj⟩ := G30.chooseTag (show (row A i).card ≤ 29 from k.le.trans (by decide))
  obtain ⟨I,B,h,n,z,e,_⟩ := Span.tag f a ne inj
  have size := (card_image_of_injOn inj).trans k
  have v := (tw h size (by omega) (by omega)).1
  have u0 := blankMass b i
  rw [m,k] at u0
  by_contra! gt
  by_cases eq : cost A i=123
  · obtain ⟨t,mt,p⟩ := Sharp.census Span.rowCaps.routes h size n (z.trans eq)
    rw [e] at p
    have u := Span.rowCaps.second t mt A f a i ne k g inj p
    omega
  obtain ⟨t,mt,p⟩ := Span.case124 h size n (by omega)
  rw [e] at p
  have u := Span.rowCaps.third t mt A f a i ne k g inj p
  omega

theorem not117 (f : Free A) (a : Blank A) (b : Blank (tr A)) (m : total A=329)
    (ne : i≠dummy) (k : d A i=11) (w : cost A i=117) (lo : ∀ x ∈ row A i,8 ≤ d (tr A) x) : False := by
  obtain ⟨g,inj⟩ := G30.chooseTag (show (row A i).card ≤ 29 from k.le.trans (by decide))
  obtain ⟨I,B,h,n,z,e,l⟩ := Span.tag f a ne inj
  have q := Span.case117 h ((card_image_of_injOn inj).trans k) n (z.trans w) (by
    intro x mx
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mx
    have := lo _ mj
    have := l _ mj
    omega)
  rw [e] at q
  have u := Span.rowCaps.first A f a i ne k g inj q
  have s := blankMass b i
  rw [m,k,w] at s
  omega

/-- Only the weight-116 projected families remain to be supplied. -/
def Test116 := ∀ A : Mat30, Free A → Blank A → Blank (tr A) → total A=329 →
  ∀ i, i≠dummy → d A i=11 → cost A i=116 → (∀ x∈row A i,8≤d (tr A) x) → False
def rebate (k : ℕ) := if k≤7 then 2 else 0
def lowPay (A : Mat30) (i : Span.V) := rebate (d A i)*d A i
def lowReceive (A : Mat30) (i : Span.V) := ∑ j∈row A i,rebate (d (tr A) j)
theorem acrossLow (A : Mat30) :
    ∑ i,lowReceive A i = ∑ j,lowPay (tr A) j := by
  unfold lowReceive lowPay
  simp only [row,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
  rfl

theorem bound (cert : Test116) (f : Free A) (a : Blank A) (b : Blank (tr A)) (m : total A=329)
    (i : Span.V) :
    15*d A i + cost A i + Ten329.send A i + lowPay A i + (if i=dummy then 170 else 0)
      ≤ d A i*(d A i-1)+170+Ten329.recv A i+lowReceive A i := by
  by_cases ne : i=dummy
  · subst i
    simp [Ten329.send,lowPay,cost,d,weight,show row A dummy=∅ from a]
    omega
  rw [if_neg ne,add_zero,lowPay]
  by_cases ex : d A i=10 ∨ d A i=13
  · have := Ten329.bound f a b ex
    rw [rebate,if_neg (by omega),zero_mul,add_zero];omega
  rw [Ten329.none _ _ (by omega),add_zero]
  by_cases lo : d A i≤9
  · have v := smallK (packRow A f i) lo
    rw [show (univ.erase i).card=29 by simp] at v
    change 3*cost A i ≤ (d A i).choose 3+29*8 at v
    generalize d A i=k at v lo ⊢
    interval_cases k <;> norm_num [rebate,Nat.choose] at v ⊢ <;> omega
  rw [rebate,if_neg (by omega),zero_mul,add_zero]
  by_cases big : 14≤d A i
  · have z := Span.large f a ne (show 13≤d A i by omega)
    have lm : d A i≤30 := (card_le_univ _).trans (by simp)
    generalize d A i=k at lm z big ⊢
    interval_cases k <;> norm_num at z ⊢ <;> omega
  by_cases k : d A i=12
  · have := maxTwelve f a b m ne k
    rw [k];omega
  have j : d A i=11 := by omega
  have base := Span.startBound f a ne (show d A i≤12 by omega)
  rw [j] at base ⊢
  by_cases h : ∃ x∈row A i,d (tr A) x≤7
  · obtain ⟨x,mx,lx⟩ := h
    have d0 : 2≤lowReceive A i := by
      have q := single_le_sum (f:=fun x=>rebate (d (tr A) x)) (fun _ _ => Nat.zero_le _) mx
      rw [rebate,if_pos lx] at q
      exact q
    omega
  push Not at h
  have ha : cost A i≠117 := fun z=>not117 f a b m ne j z h
  have hb : cost A i≠116 := fun z=>cert A f a b m i ne j z h
  omega

theorem stop (cert : Test116) (f : Free A) (m : total A=329)
    (a : Blank A) (b : Blank (tr A)) : False := by
  have mt := (trTotal A).trans m
  have l := sum_le_sum (s:=univ) (fun i _ => bound cert f a b m i)
  have r := sum_le_sum (s:=univ) (fun i _ => bound cert (trFree f) b a mt i)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    Ten329.exchange,acrossLow,sum_ite_eq',mem_univ,if_true,show tr (tr A)=A from rfl] at l r
  have h : ∑ i,d A i=329 := m
  have g : ∑ i,d (tr A) i=329 := mt
  have a1 : (∑ i,d A i*(d A i-1))=∑ j : Span.V,cost (tr A) j := (costSum (tr A)).symm
  have b1 : (∑ i,d (tr A) i*(d (tr A) i-1))=∑ j : Span.V,cost A j := (costSum A).symm
  rw [a1,h] at l
  rw [b1,g] at r
  omega
#print axioms maxTwelve
#print axioms not117
#print axioms stop
end Finite329
