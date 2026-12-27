import CoverRetag29
import Perm5
open Finset F5
namespace Cov29
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- The selector attached to each output word is always in range.
    It need not be injective in order to prove containment. -/
def source (a j : ℕ) : ℕ := ((a >>> (5*j)) &&& 31) % 28

theorem source_lt (a j : ℕ) : source a j<28 :=
  Nat.mod_lt _ (by decide)

theorem wordBit (w j : ℕ) {i : ℕ} (hi : i<11) :
    (extract w j).testBit i=w.testBit (12*j+i) := by
  rw [extract,Nat.testBit_and,Nat.testBit_shiftRight,
      show (4095:ℕ)=2^12-1 by decide,Nat.testBit_two_pow_sub_one,
      decide_eq_true (show i<12 by omega),Bool.and_true]

theorem pastWord (w j : ℕ) {i : ℕ} (hi : 12 ≤ i) :
    (extract w j).testBit i=false := by
  rw [extract,Nat.testBit_and,show (4095:ℕ)=2^12-1 by decide,
      Nat.testBit_two_pow_sub_one,decide_eq_false (Nat.not_lt.mpr hi),Bool.and_false]

/-- Earlier words and a newly appended word occupy disjoint bit ranges. -/
theorem reorderBit (L a n j : ℕ) {i : ℕ} (hi : i<11) :
    (reorder L a n).testBit (12*j+i) =
      if j<n then (extract L (source a j)).testBit i else false := by
  induction n with
  | zero => simp [reorder]
  | succ n ih =>
    rw [reorder,Nat.testBit_or,ih,Nat.testBit_shiftLeft]
    change ((if j<n then (extract L (source a j)).testBit i else false) ||
      (decide (12*j+i≥12*n) && (extract L (source a n)).testBit (12*j+i-12*n))) = _
    rcases lt_trichotomy j n with lt|eq|gt
    · rw [if_pos lt,if_pos (show j<n+1 by omega),
          decide_eq_false (show ¬12*j+i≥12*n by omega)]
      simp
    · subst j
      rw [if_neg (Nat.lt_irrefl _),if_pos (Nat.lt_succ_self _),
          decide_eq_true (show 12*n+i≥12*n by omega),
          show 12*n+i-12*n=i by omega]
      simp
    rw [if_neg (show ¬j<n by omega),if_neg (show ¬j<n+1 by omega),
        pastWord _ _ (show 12≤12*j+i-12*n by omega)]
    simp

theorem strideMask :
    (List.range 28).all (fun j => ((((1 : ℕ) <<< 336)-1)/4095).testBit (12*j)) := by
  decide +kernel

theorem pickedBit (w i : ℕ) {j : ℕ} (hj : j<28) :
    (pick w i).testBit (12*j)=w.testBit (12*j+i) := by
  have mask : ((((1:ℕ) <<< 336)-1)/4095).testBit (12*j)=true :=
    List.all_eq_true.mp strideMask _ (List.mem_range.mpr hj)
  rw [pick,Nat.testBit_and,Nat.testBit_shiftRight,mask,Bool.and_true,Nat.add_comm i]

theorem tagIndex {p q : ℕ} (ok : permutation p q) (i : Fin 11) :
    digit p i < 11 ∧ digit q (digit p i) = i.val := by
  unfold permutation at ok
  have h := List.all_eq_true.mp ok i.val (List.mem_range.mpr i.isLt)
  simpa only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using h

theorem tagDigit {p q : ℕ} (ok : permutation p q) (i : Fin 11) :
    (rho 11 p i).val = digit p i :=
  Nat.mod_eq_of_lt (tagIndex ok i).1

theorem tagPerm {p q : ℕ} (ok : permutation p q) : goodPerm 11 p q := by
  unfold goodPerm
  apply List.all_eq_true.mpr
  intro i _
  apply beq_iff_eq.mpr
  apply Fin.ext
  change digit q (rho 11 p i).val % 11=i.val
  rw [tagDigit ok,(tagIndex ok i).2,Nat.mod_eq_of_lt i.isLt]

theorem tagMoves {L target p q a j : ℕ} (ok : retag L target p q a)
    (hj : j<28) : moved 11 p (extract target j) (extract L (source a j)) := by
  rw [retag,Bool.and_eq_true] at ok
  unfold moved
  apply List.all_eq_true.mpr
  intro i _
  apply beq_iff_eq.mpr
  have z := beq_iff_eq.mp (List.all_eq_true.mp ok.2 i.val (List.mem_range.mpr i.isLt))
  rw [wordBit _ _ i.isLt,← pickedBit target i.val hj,z,pickedBit _ _ hj,
      ← tagDigit ok.1 i,reorderBit _ _ _ _ (rho 11 p i).isLt,if_pos hj]

/-- Transfer all 28 projected rows through the permutation certified
    by the packed checker. -/
theorem exchange {L target p q a : ℕ} {X : Finset F5.V} {F : F5.Family}
    {f : Fin 11 → F5.V} (ok : Cov29.retag L target p q a) (hf : F5.Labels X f)
    (haveL : ∀ i<28, F5.rel f (Cov29.extract L i) ∈ F) :
    F5.Present 11 X F (Cov29.tile target) := by
  have hp := ok
  rw [retag,Bool.and_eq_true] at hp
  have r : Function.Injective (rho 11 p) := permOk (tagPerm hp.1)
  refine ⟨f ∘ rho 11 p,⟨hf.1.comp r,fun i => hf.2 _⟩,?_⟩
  intro z mz
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mz
  have v := tagMoves ok (List.mem_range.mp mj)
  rw [rel,← image_image,moveSet r v]
  exact haveL _ (source_lt _ _)

#check exchange
#print axioms exchange
end Cov29
