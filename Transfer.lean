import PairTen
import Inner13
open Finset Z R2
namespace Sharp
abbrev M := Mat 29
set_option maxHeartbeats 2200000

def ask (A : M) (i x : V) := d (tr A) x=13 ∧
  ∃ y ∈ row A i, x≠y ∧ 6 ≤ (row (tr A) x ∩ row (tr A) y).card
instance (A : M) (i x : V) : Decidable (ask A i x) := by unfold ask;infer_instance

def coin (A : M) (i x : V) : ℕ :=
  if d A i ≤ 9 then 10-d A i else if d A i=10 ∧ ask A i x then 1 else 0
def send (A : M) (i : V) := ∑ x ∈ row A i, coin A i x
def recv (A : M) (i : V) := ∑ x ∈ row A i, coin (tr A) x i
theorem conserve (A : M) : ∑ i, recv A i = ∑ j, send (tr A) j := by
  unfold recv send row
  simp_rw [sum_filter]
  rw [sum_comm]
  rfl

theorem sentTen (A : M) (f : Free A) (i : V) (k : d A i=10) :
    2*cost A i + send A i ≤ 224 + recv A i := by
  let I := univ.erase i
  let B j := row A i ∩ row A j
  have pk : Pack (row A i) I B := packRow A f i
  have ic : I.card=28 := by simp [I]
  by_cases w : 110 ≤ cost A i
  · let U := (row A i).filter (ask A i)
    have e : send A i=U.card := by
      unfold send U
      rw [card_filter]
      apply sum_congr rfl
      intro x _
      simp [coin,k]
    rw [e]
    apply le_trans _ (Nat.le_add_right _ _)
    apply payers pk k ic w U (filter_subset _ _)
    intro x mx
    obtain ⟨xi,_,y,yi,ne,s⟩ := mem_filter.mp mx
    refine ⟨y,yi,ne,?_⟩
    have r : I.filter (fun j => x ∈ B j ∧ y ∈ B j) =
        (row (tr A) x ∩ row (tr A) y).erase i := by
      ext j
      simp only [I,B,mem_filter,mem_erase,mem_univ,true_and,mem_inter,xi,yi]
      simp [row,tr,and_assoc]
    rw [r]
    have q : i ∈ row (tr A) x ∩ row (tr A) y :=
      mem_inter.mpr ⟨by simpa [row,tr] using xi,by simpa [row,tr] using yi⟩
    rw [card_erase_of_mem q]
    omega
  have t := sum_le_sum (s:=row A i) (f:=fun x => 9+3*coin A i x)
    (g:=fun x => (out A i x).card + coin (tr A) x i) (by
       intro x mx
       have h : (out A i x).card+1=d (tr A) x :=
         card_erase_add_one (show i ∈ row (tr A) x by simpa [row,tr] using mx)
       unfold coin
       rw [k]
       split_ifs <;> first | omega | (unfold ask at *;grind))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at t
  change d A i*9 + 3*send A i ≤ occ A i (row A i)+recv A i at t
  rw [occCost] at t
  omega

theorem getThirteen (A : M) (f : Free A) (i : V) (k : d A i=13)
    (w : 131 ≤ cost A i) : cost A i=131 ∧ 2 ≤ recv A i := by
  let I := univ.erase i
  let B j := row A i ∩ row A j
  have pk : Pack (row A i) I B := packRow A f i
  have ic : I.card=28 := by simp [I]
  obtain ⟨e,j,mj,c,p⟩ := critical13 pk k ic w
  refine ⟨e,?_⟩
  let H := (B j).filter fun x => load I B x=9
  have sub : H ⊆ row A i := (filter_subset _ _).trans inter_subset_left
  apply le_trans _ (show (∑ x ∈ H, coin (tr A) x i) ≤ recv A i from sum_le_sum_of_subset sub)
  have s (x) (mx : x ∈ H) : 1 ≤ coin (tr A) x i := by
    obtain ⟨h,l⟩ := mem_filter.mp mx
    obtain ⟨a,b⟩ := mem_inter.mp h
    have t : (I.filter fun j => x ∈ B j) = (row (tr A) x).erase i := by
      ext y
      simp only [I,B,mem_filter,mem_erase,mem_univ,true_and,mem_inter,a]
      simp [row,tr]
    have g : load I B x+1=d (tr A) x := by
      rw [load,t]
      exact card_erase_add_one (show i ∈ row (tr A) x by simpa [row,tr] using a)
    have q : ask (tr A) x i := ⟨k,j,by simpa [row,tr] using b,(mem_erase.mp mj).1.symm,c.ge⟩
    simp [coin,q,show d (tr A) x=10 by omega]
  have u := sum_le_sum s
  rw [sum_const,smul_eq_mul,mul_one] at u
  exact p.trans u
#print axioms sentTen
#print axioms getThirteen
end Sharp
