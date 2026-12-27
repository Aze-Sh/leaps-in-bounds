import OuterTree28
import MaskRead28
import Mask11
open Finset
open F5 (Bucket Bins conflicts has3)
open Quick (pack unit base b)
namespace Mark28
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {n m r p k j : ℕ} {D : Bucket}

theorem slot (f : ℕ → ℕ) (small : ∀ i∈List.range n, f i<base) (hj : j<n) :
    (pack (List.range n) f).testBit (29*j)=(f j).testBit 0 := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    have h := small 0 (List.mem_range.mpr (Nat.succ_pos n))
    rw [List.range_succ_eq_map,Quick.packCons,Bit11.packMap,Quick.step h]
    cases j with
    | zero => simp
    | succ j =>
      rw [if_neg (by omega),Nat.mul_succ,Nat.add_sub_cancel]
      exact ih (fun i => f i.succ) (fun i mi => small i.succ (List.mem_range.mpr (Nat.succ_lt_succ (List.mem_range.mp mi))))
        (Nat.lt_of_succ_lt_succ hj)

theorem unitSlot (hj : j<n) : (I11.unit n).testBit (29*j) = true := by
  have h := slot (fun _ => 1) (fun _ _ => by decide) hj
  rw [Quick.packUnit,List.length_range,mul_one] at h
  exact h

theorem bitsBound (v : witness n p) : p<2^(29*n) := by
  have t : p &&& (unit n*(b-1))=p := beq_iff_eq.mp v
  have a : p≤unit n*(b-1) := t ▸ Nat.and_le_right
  have l : b-1≤base-1 := by decide
  rw [← Quick.unitEq,mul_comm (base-1)]
  exact Nat.lt_succ_of_le (a.trans (Nat.mul_le_mul_left (unit n) l)) 

theorem rawWords (h : p<2^(29*n)) :
    pack (List.range n) (fun i => (p >>> (29*i)) % base)=p := by
  induction n generalizing p with
  | zero =>
    have : p=0 := by simpa using h
    simp [this,pack,Quick.stack]
  | succ n ih =>
    rw [List.range_succ_eq_map,Quick.packCons,Bit11.packMap]
    have v : p >>> 29 < 2^(29*n) := by
      rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by decide : 0<2^29),← pow_add,← Nat.mul_succ]
      exact h
    have eq (i : ℕ) : (p >>> (29*i.succ))%base=((p >>> 29) >>> (29*i))%base := by
      rw [Nat.mul_succ,add_comm,Nat.shiftRight_add]
    simp_rw [eq]
    rw [ih v,Nat.mul_zero,Nat.shiftRight_zero,Nat.shiftRight_eq_div_pow,
        mul_comm _ base]
    exact Nat.mod_add_div p base

theorem rawData (ok : witness n p) :
    pack (List.range n) (I11.pix p)=p := by
  let C := List.range n
  have v : (pack C (fun i => (p >>> (29*i))%base)) &&&
      (pack C (fun _ => b-1))=p := by
    unfold C
    rw [rawWords (bitsBound ok),Quick.packUnit,List.length_range]
    exact beq_iff_eq.mp ok
  rw [Quick.packAnd (by intro i _; exact Nat.mod_lt _ (by decide : 0<base))
    (by intro i _;decide)] at v
  refine (Quick.packCongr ?_).trans v
  intro i _
  unfold I11.pix
  change _ &&& (b-1) = _
  have u : b-1=2^28-1 := by decide
  rw [u,Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_mod_of_dvd _ (show 2^28∣base from ⟨2,by decide⟩)).symm

theorem pixSmall (p i : ℕ) : I11.pix p i<b := Nat.and_le_right.trans_lt (by decide)

theorem written (ok : witness n p) (d : Even.Small D) (hr : r<b)
    (hj : j<n) (v : conflicts D r (I11.pix p j)=false) :
    (I11.active D n p r).testBit (29*j)=false := by
  let Y := (List.range n).map (I11.pix p)
  have hw : Bit11.Source D Y n p (I11.gains Y) := by
    refine ⟨d,?_,by simp [Y],?_,rfl⟩
    · intro x mx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mx
      exact pixSmall _ _
    rw [Bit11.sameStack]
    exact rawData ok
  rw [Bit11.activeOk hw hr,slot _ _ hj]
  · simp [Bit11.hidden,v]
  intro i _
  unfold Bit11.hidden
  split <;> decide

theorem entryBound (ok : witness n p) {x : ℕ} (nz : 0<x)
    (eq : I11.pix p j=x) : j<n := by
  by_contra! gt
  have small : p < 2^(29*j) :=
    (bitsBound ok).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [I11.pix,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt small,Nat.zero_and] at eq
  omega

#print axioms written
end Mark28
