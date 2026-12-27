import CostLarge
open Finset Z R2
namespace Mark
variable {A : M} {i : P}
set_option maxHeartbeats 1800000
def receives (A : M) (i x : P) : Prop :=
  d A i=10 ∧ 115 ≤ cost A i ∧ d (tr A) x=13 ∧
  ∀ y ∈ (row (tr A) x).erase i, (row A i ∩ row A y).card=4
instance (A : M) (i x : P) : Decidable (receives A i x) := by unfold receives;infer_instance
def unit (A : M) (i x : P) : ℕ :=
  if d A i≤7 then 4 else if receives (tr A) x i then 1 else 0
def send (A : M) (i : P) := ∑ x ∈ row A i, unit A i x
def recv (A : M) (i : P) := ∑ x ∈ row A i, unit (tr A) x i
theorem conserved (A : M) : ∑ i, recv A i = ∑ j, send (tr A) j := by
  unfold recv send row
  simp_rw [sum_filter]
  rw [sum_comm]
  rfl

theorem sumAcross (S J : Finset P) (B : P → Finset P) (g : P → ℕ) :
    ∑ x ∈ S, ∑ i ∈ J with x ∈ B i, g i = ∑ i ∈ J, (B i ∩ S).card*g i := by
  simp only [sum_filter,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,show S.filter (· ∈ B i) = B i ∩ S by rw [filter_mem_eq_inter,inter_comm]]
  rw [sum_const,smul_eq_mul]

theorem lowPaid (f : Free A) (deg : d A i=10) (w : 115 ≤ cost A i) :
    2*cost A i ≤ 228+recv A i := by
  let I : Finset P := univ.erase i
  let X : Finset P := row A i
  let B (j : P) : Finset P := X ∩ row A j
  let gap (j : P) := 4-(B j).card
  have xc : X.card=10 := deg
  have h : Pack X I B := packRow A f i
  have ic : I.card=29 := by simp [I]
  have sm (j) (mj : j ∈ I) : (B j).card ≤ 4 := G30.nearLow f ⟨deg,w⟩ j (mem_erase.mp mj).1
  have tot := sum_congr (s₁:=I) rfl (f:=fun j => (B j).card+gap j)
    (g:=fun _ => 4) (fun j mj => Nat.add_sub_of_le (sm j mj))
  rw [sum_add_distrib,sum_const,smul_eq_mul,ic] at tot
  change cost A i+(∑ j ∈ I, gap j)=29*4 at tot
  have localPay (x) (mx : x ∈ X) :
      load I B x ≤ 11+unit (tr A) x i+(∑ j ∈ I with x ∈ B j, gap j) := by
    let J : Finset P := I.filter (x ∈ B ·)
    have inside : J ⊆ I := filter_subset _ _
    have hit (j) (mj : j ∈ J) := (mem_filter.mp mj).2
    have u := pairPack (restrictPack h inside) hit (X.erase x) (notMem_erase _ _)
    rw [card_erase_of_mem mx,xc] at u
    have v := sum_le_sum (s:=J) (f:=fun _ => 3)
      (g:=fun j => (B j ∩ X.erase x).card.choose 2+2*gap j) (by
        intro j mj
        have a := sm _ (inside mj)
        have b := card_pos.mpr (show (B j).Nonempty from ⟨x,hit _ mj⟩)
        rw [show B j ∩ X.erase x=(B j).erase x by
          ext y; simp only [mem_inter,mem_erase];exact ⟨fun q => ⟨q.2.1,q.1⟩,fun q => ⟨q.2,q.1,h.sub _ (inside mj) q.2⟩⟩,
          card_erase_of_mem (hit _ mj)]
        unfold gap
        generalize (B j).card=r at a b ⊢
        interval_cases r <;> decide)
    rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at v
    have d0 : (∑ j ∈ J, gap j) ≤ ∑ j ∈ I, gap j := sum_le_sum_of_subset inside
    norm_num [Nat.choose] at u
    change J.card ≤ 11+unit (tr A) x i+∑ j ∈ J, gap j
    by_cases less : J.card≤11
    · omega
    have count : J.card=12 := by omega
    by_cases pos : 0 < ∑ j ∈ J, gap j
    · omega
    have e : J=(row (tr A) x).erase i := by
      ext y
      simp only [J,I,B,mem_filter,mem_erase,mem_univ,true_and,mem_inter,mx]
      simp [row,tr]
    have s : d (tr A) x=13 := by
      have g := card_erase_add_one (show i ∈ row (tr A) x by simpa [X,row,tr] using mx)
      rw [← e,count] at g
      exact g.symm
    have recp : receives A i x := by
      refine ⟨deg,w,s,?_⟩
      rw [← e]
      intro j mj
      have vj := single_le_sum (f:=gap) (fun _ _ => Nat.zero_le _) mj
      have := sm j (inside mj)
      change (B j).card=4
      change 4-(B j).card ≤ ∑ j ∈ J, gap j at vj
      omega
    have z : unit (tr A) x i=1 := by simp [unit,s,show tr (tr A)=A by rfl,recp]
    omega
  have v := sum_le_sum localPay
  rw [loadTotal h.sub,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,xc,
    sumAcross] at v
  have u := sum_le_sum (s:=I) (f:=fun j => (B j ∩ X).card*gap j)
    (g:=fun j => 3*gap j) (by
      intro j mj
      rw [inter_eq_left.mpr (h.sub _ mj)]
      have := sm j mj
      unfold gap
      generalize (B j).card=t at this ⊢
      interval_cases t <;> decide)
  rw [← mul_sum] at u
  change cost A i ≤ 10*11+recv A i+∑ j ∈ I, (B j ∩ X).card*gap j at v
  omega
#print axioms lowPaid
end Mark
