import Weighted310
import R2Outside
open Finset Z R2
namespace D310
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

abbrev P := Fin 28
abbrev M := Mat 28
def lo (k : ℕ) := if k<11 then 1 else 0
def mid (k : ℕ) := if k=11 then 1 else 0
def hi (k : ℕ) := if 11<k then 1 else 0
def l (k : ℕ) := 11-k
def w (k : ℕ) := k-11
def phi (k : ℕ) := l k*l k+w k*w k
def cap (k : ℕ) :=
  if k≤9 then (k.choose 3+216)/3 else if k=10 then 107 else
  if k=11 then 112 else if k=12 then 118 else 9*k+9
def q (k : ℕ) := 10*k-cap k
def gain (k : ℕ) := cap k-10*k
def sm (k : ℕ) := if k<11 then gain k else 0
def C (A : M) (g : ℕ → ℕ) := ∑ i,g (d A i)
def Zed (A : M) (i : P) := ∑ j∈row A i, w (d (tr A) j)
def Neg (A : M) (i : P) := ∑ j∈row A i, l (d (tr A) j)
def lowSum (A : M) := ∑ i, lo (d A i)*Zed A i
def highSum (A : M) := ∑ i, hi (d A i)*Zed A i
def tripleSum (A : M) := ∑ i, (Zed A i).choose 3

theorem dBound (A : M) (i : P) : d A i≤28 := by simpa [d] using card_le_univ (row A i)

theorem across (A : M) (f g : P → ℕ) :
    ∑ i, f i*(∑ j∈row A i,g j) = ∑ j, g j*(∑ i∈row (tr A) j,f i) := by
  simp only [row,tr,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [mul_comm]))

theorem zTotal (A : M) :
    (∑ i,Zed A i) = C (tr A) (fun k => w k*k) := by
  have h := across A (fun _ => 1) (fun j => w (d (tr A) j))
  simpa [C,d,Zed] using h

theorem tripleInter {A : M} (f : Free A) (i j k : P)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    (row A i ∩ row A j ∩ row A k).card ≤ 2 := by
  have u := (packRow _ f i).meet j (mem_erase.mpr ⟨ij.symm,mem_univ _⟩)
    k (mem_erase.mpr ⟨ik.symm,mem_univ _⟩) jk
  refine le_trans (card_le_card ?_) u
  intro x mx
  simp only [mem_inter] at mx ⊢
  exact ⟨mx.1,mx.1.1,mx.2⟩

theorem pairInter {A : M} (f : Free A) (j k : P) (ne : j≠k) :
    (row A j ∩ row A k).card ≤ (52+C (tr A) l)/9 := by
  let S := row A j ∩ row A k
  have lb := sum_le_sum (s:=S) (f:=fun _ => (11:ℕ))
    (g:=fun i => d (tr A) i + l (d (tr A) i))
    (by intro i _; unfold l; omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at lb
  have dl : (∑ i∈S, l (d (tr A) i)) ≤ C (tr A) l := sum_le_sum_of_subset (subset_univ _)
  have equal : (∑ i∈S,d (tr A) i) = ∑ a, (S ∩ row A a).card := by
    rw [← sumLoads]
    simp only [load,d]
    congr 1
    ext i;congr 1;ext a;simp [row,tr]
  rw [equal] at lb
  have mj : k∈(univ.erase j) := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have v := sum_le_card_nsmul ((univ.erase j).erase k) (fun a => (S ∩ row A a).card) 2
    (by
      intro a ma
      obtain ⟨ak,rest⟩ := mem_erase.mp ma
      exact tripleInter f j k a ne (mem_erase.mp rest).1.symm ak.symm)
  have sj : S ∩ row A j = S := inter_eq_left.mpr inter_subset_left
  have sk : S ∩ row A k = S := inter_eq_left.mpr inter_subset_right
  rw [card_erase_of_mem mj,smul_eq_mul,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin] at v
  rw [←add_sum_erase _ _ (mem_univ j), ←add_sum_erase _ _ mj,sj,sk] at lb
  change S.card ≤ _
  omega
#print axioms pairInter
end D310
