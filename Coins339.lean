import Left339
import Right339
open Finset Z R2
namespace Span
set_option maxHeartbeats 3000000
theorem aroundBlank {A : Mat30} (f : Free A) (blank : Blank (tr A)) {i x : V} (l : d A i=10) (m : x ∈ row A i)
    (cross : ∀ y ∈ (row (tr A) x).erase i, (row A i ∩ row A y).card=4) :
    d (tr A) x ≤ 13 ∧ (d (tr A) x=13 → cost (tr A) x ≤ 125) := by
  let X := (row (tr A) x).erase i
  let I := univ.erase x
  let B j := X ∩ row (tr A) j
  let L := (row A i).erase x
  have sub : L ⊆ I := erase_subset_erase _ (subset_univ _)
  have lc : L.card=9 := by unfold L; rw [card_erase_of_mem m,show (row A i).card=10 from l]
  have mx : i ∈ row (tr A) x := by simpa [row,tr] using m
  have xc : X.card+1=d (tr A) x := card_erase_add_one mx
  have h : Pack X I B := rowBound _ (trFree f) _ _ (erase_subset _ _)
  have loads (y) (my : y ∈ X) : load L B y=3 := by
    obtain ⟨ne,inc⟩ := mem_erase.mp my
    have t := cross y my
    have e : L.filter (y ∈ B ·) = (row A i ∩ row A y).erase x := by
      ext z
      simp only [L,B,mem_filter,mem_inter,mem_erase,my,true_and]
      simp [row,tr,and_assoc]
    rw [load,e,card_erase_of_mem (mem_inter.mpr ⟨m,by simpa [row,tr] using inc⟩),t]
  have lin (j) (mj : j ∈ L) (k) (mk : k ∈ L) (ne : j≠k) :
      (B j ∩ B k).card ≤ 1 := by
    let C r := row (tr A) x ∩ row (tr A) r
    have t : (C j ∩ C k).card ≤ 2 := (packRow (tr A) (trFree f) x).meet j (sub mj) k (sub mk) ne
    have inC (r) (mr : r ∈ L) : i ∈ C r :=
      mem_inter.mpr ⟨mx,by simpa [row,tr] using (mem_erase.mp mr).2⟩
    have e : B j ∩ B k = (C j ∩ C k).erase i := by
      ext z;simp only [B,C,X,mem_inter,mem_erase];tauto
    rw [e,card_erase_of_mem (mem_inter.mpr ⟨inC j mj,inC k mk⟩)]
    omega
  have small (j) (mj : j ∈ L) : (B j).card ≤ 4 := by
    have a := sum_le_card_nsmul (L.erase j) (fun k => (B j ∩ B k).card) 1
      (fun k mk => lin j mj k (mem_erase.mp mk).2 (mem_erase.mp mk).1.symm)
    rw [smul_eq_mul,card_erase_of_mem mj,lc] at a
    have s := sum_congr (s₁:=B j) rfl (fun y my => loads y (h.sub j (sub mj) my))
    rw [sumLoads,← add_sum_erase _ _ mj,inter_self,sum_const,smul_eq_mul] at s
    omega
  have t := sum_congr (s₁:=X) rfl loads
  rw [loadTotal (fun j mj => h.sub j (sub mj)),sum_const,smul_eq_mul] at t
  have a := sum_le_card_nsmul L (fun j => (B j).card) 4 small
  rw [smul_eq_mul,lc] at a
  unfold weight at t
  have ax : X.card * 3 ≤ 36 := t ▸ a
  have xx : X.card ≤ 12 := by omega
  refine ⟨by omega,fun k => ?_⟩
  have four (j) (mj : j ∈ L) : (B j).card=4 := by
    have u := sum_le_card_nsmul (L.erase j) (fun k => (B k).card) 4
      (fun k mk => small k (mem_erase.mp mk).2)
    rw [smul_eq_mul,card_erase_of_mem mj,lc] at u
    rw [← add_sum_erase _ _ mj] at t
    have := small j mj
    omega
  have neq : x≠dummy := ne_of_mem_of_not_mem m (noDummy blank i)
  have md : dummy ∈ I := mem_erase.mpr ⟨neq.symm,mem_univ _⟩
  have ls : L ⊆ I.erase dummy := by
    intro z mz
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem (mem_erase.mp mz).2 (noDummy blank i),sub mz⟩
  have b := nineBudget (restrictPack h (erase_subset dummy I)) (by omega) ls lc four lin
  have ic : (I.erase dummy).card=28 := nrows neq
  have rm : weight I B=weight (I.erase dummy) B := by
    unfold weight
    rw [← add_sum_erase _ _ md,show B dummy=∅ by simp [B,show row (tr A) dummy=∅ from blank],card_empty,Nat.zero_add]
  rw [← rm,ic] at b
  have w : weight I B + 9 = cost (tr A) x := by
    rw [← occCost,occ,← add_sum_erase (row (tr A) x) (fun j => (out (tr A) x j).card) mx]
    have r : (out (tr A) x i).card = 9 := lc
    have y : weight I B = occ (tr A) x X := (occWeight _ _ _).symm
    rw [r,y,Nat.add_comm]
    rfl
  omega

def wants (A : Mat30) (i x : V) : Prop :=
  d A i=10 ∧ d (tr A) x=13 ∧
  ∀ y ∈ (row (tr A) x).erase i,(row A i ∩ row A y).card=4
instance (A : Mat30) (i x : V) : Decidable (wants A i x) := by unfold wants;infer_instance

def coin (A : Mat30) (i x : V) : ℕ :=
  if d A i≤7 then 4 else if wants (tr A) x i then 1 else 0
def send (A : Mat30) (i : V) := ∑ x ∈ row A i, coin A i x
def recv (A : Mat30) (i : V) := ∑ x ∈ row A i, coin (tr A) x i
theorem exchange (A : Mat30) : ∑ i, recv A i = ∑ j, send (tr A) j := by
  unfold recv send row
  simp_rw [sum_filter]
  rw [sum_comm]
  rfl

theorem none (A : Mat30) (i : V) (lo : 8 ≤ d A i) (ne : d A i≠13) : send A i=0 := by
  unfold send
  apply sum_eq_zero
  intro x _
  have b : ¬wants (tr A) x i := fun a => ne a.2.1
  simp [coin,b,show ¬ d A i≤7 by omega]

theorem buyer (A : Mat30) (i : V) : Mark.recv A i ≤ recv A i := by
  apply sum_le_sum
  intro x _
  by_cases t : Mark.receives (tr (tr A)) i x
  · have g : wants (tr (tr A)) i x := ⟨t.1,t.2.2⟩
    simp [Mark.unit,coin,t,g]
  simp [Mark.unit,coin,t]
  split <;> simp_all only [Nat.zero_le,le_refl]
#print axioms aroundBlank
end Span
