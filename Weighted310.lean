import Global
open Finset Z
namespace D310
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

/-- Binomial addition for the second and third moments. -/
theorem c2 (x y : ℕ) : (x+y).choose 2=x.choose 2+x*y+y.choose 2 := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ (x+y) 1, Nat.choose_succ_succ y 1,ih,
        Nat.choose_one_right,Nat.choose_one_right]
    ring

theorem c3 (x y : ℕ) :
    (x+y).choose 3=x.choose 3+x.choose 2*y+x*y.choose 2+y.choose 3 := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ (x+y) 2, Nat.choose_succ_succ y 2,ih,c2,
        Nat.choose_succ_succ y 1,Nat.choose_one_right]
    ring

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {S : Finset α} {I : Finset ι} {B : ι → Finset α} {t : ℕ}

def reach (I : Finset ι) (B : ι → Finset α) (w : ι → ℕ) (i : α) :=
  ∑ j ∈ I, if i ∈ B j then w j else 0

theorem one (w : ι → ℕ) (h : ∀ j ∈ I,(S ∩ B j).card ≤ t) :
    ∑ i ∈ S, reach I B w i ≤ t*(∑ j ∈ I, w j) := by
  unfold reach
  rw [sum_comm,mul_sum]
  refine sum_le_sum (fun j mj => ?_)
  rw [←sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (h _ mj)

theorem two (w : ι → ℕ)
    (a : ∀ j ∈ I,(S ∩ B j).card ≤ t+2)
    (b : ∀ j ∈ I,∀ k ∈ I,j≠k → (S ∩ B j ∩ B k).card ≤ 2) :
    ∑ i ∈ S, (reach I B w i).choose 2 ≤
      2*(∑ j ∈ I,w j).choose 2+t*(∑ j ∈ I,(w j).choose 2) := by
  induction I using Finset.induction_on with
  | empty => simp [reach]
  | @insert j J n ih =>
    have sub : J⊆insert j J := subset_insert _ _
    have u := ih (fun k mk => a k (sub mk)) (fun k mk l ml => b k (sub mk) l (sub ml))
    have x := one (S:=S ∩ B j) (I:=J) (B:=B) (t:=2) w
      (fun k mk => b j (mem_insert_self _ _) k (sub mk) (by rintro rfl;contradiction))
    have y := Nat.mul_le_mul_right ((w j).choose 2) (a j (mem_insert_self _ _))
    have p (i : α) : (reach (insert j J) B w i).choose 2 =
        (reach J B w i).choose 2 +
          (if i∈B j then w j*reach J B w i else 0) +
          (if i∈B j then (w j).choose 2 else 0) := by
      simp only [reach,sum_insert n]
      split <;> simp [c2] <;> ring
    rw [sum_congr rfl (fun i _ => p i),sum_add_distrib,sum_add_distrib,←sum_filter,
        ←sum_filter,filter_mem_eq_inter,←mul_sum,sum_const,smul_eq_mul,sum_insert n,sum_insert n,c2]
    have e := Nat.mul_le_mul_left (w j) x
    nlinarith only [u,e,y]
/-- Three copies may arise from three, two, or one original column. -/
theorem three (w : ι → ℕ)
    (sub : ∀ j ∈ I, B j ⊆ S)
    (a : ∀ j ∈ I,∀ k ∈ I,j≠k → (B j ∩ B k).card ≤ t+2)
    (b : ∀ j ∈ I,∀ k ∈ I,∀ l ∈ I,j≠k → j≠l → k≠l → (B j ∩ B k ∩ B l).card ≤ 2) :
    (∑ i ∈ S, (reach I B w i).choose 3) +
      t*(∑ j ∈ I,w j*(w j).choose 2)+2*(∑ j ∈ I,(w j).choose 3) ≤
      2*(∑ j ∈ I,w j).choose 3+t*(∑ j ∈ I,w j)*(∑ j ∈ I,(w j).choose 2)+
        (∑ j ∈ I,(B j).card*(w j).choose 3) := by
  induction I using Finset.induction_on with
  | empty => simp [reach]
  | @insert j J n ih =>
    have s : J⊆insert j J := subset_insert _ _
    have nj (k) (mk : k∈J) : j≠k := by rintro rfl;contradiction
    have u := ih (fun k mk => sub _ (s mk)) (fun k mk l ml => a k (s mk) l (s ml))
        (fun k mk l ml r mr => b k (s mk) l (s ml) r (s mr))
    have pair (k) (mk : k∈J) : (B j ∩ B k).card ≤ t+2 :=
      a j (mem_insert_self _ _) k (s mk) (nj k mk)
    have x := one w pair
    have y := two w pair (fun k mk l ml =>
      b j (mem_insert_self _ _) k (s mk) l (s ml) (nj _ mk) (nj _ ml))
    have p (i : α) : (reach (insert j J) B w i).choose 3 =
        (reach J B w i).choose 3 +
          (if i∈B j then (w j).choose 2*reach J B w i else 0) +
          (if i∈B j then w j*(reach J B w i).choose 2 else 0) +
          (if i∈B j then (w j).choose 3 else 0) := by
      simp only [reach,sum_insert n]
      split <;> simp [c3] <;> ring
    rw [sum_congr rfl (fun i _ => p i),sum_add_distrib,sum_add_distrib,sum_add_distrib,
        ←sum_filter,←sum_filter,←sum_filter,filter_mem_eq_inter,
        inter_eq_right.mpr (sub j (mem_insert_self _ _)),←mul_sum,←mul_sum,sum_const,smul_eq_mul]
    simp only [sum_insert n,c3]
    have r := Nat.mul_le_mul_left ((w j).choose 2) x
    have v := Nat.mul_le_mul_left (w j) y
    nlinarith only [u,r,v]

#print axioms three
end D310

