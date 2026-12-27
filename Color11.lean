import Mask11
open Finset Quick
open F5 (Bucket Bins conflicts has3 pop)
open Even (Legal Firm Passes Reward Small)
namespace Bit11
set_option maxHeartbeats 550000
set_option maxRecDepth 20000
variable {D Y R : Bucket} {C : Bins} {n p g r w k : ℕ}

def score (C : Bins) (i : ℕ) := (C.filter (fun R=>decide (i∈R))).length
def Nicely (D : Bucket) (n p : ℕ) (C : Bins) :=
  ∀ R∈C, (∀ i∈R,i<n) ∧ allHit D (R.map (I11.pix p)) (R.map (I11.pix p))

theorem scoreBound (C : Bins) (i : ℕ) : score C i≤C.length := List.length_filter_le _ _

theorem scoreHead (C : Bins) (R : Bucket) (i : ℕ) :
    score (R::C) i=mark R i+score C i := by
  unfold score mark
  by_cases h : i∈R <;> simp [h,Nat.add_comm]

theorem scores (ok : Nicely D n p C) : I11.counts C=pack (List.range n) (score C) := by
  induction C with
  | nil =>
    rw [show score [] = fun _=>0 by funext i;simp [score],packUnit,Nat.mul_zero]
    rfl
  | cons R C ih =>
    have h := (ok R (by simp)).1
    have k : Nicely D n p C := fun J m=>ok J (by simp [m])
    change I11.flags R+I11.counts C=_
    rw [flagsPack h,ih k,packPlus]
    exact packCongr (fun i _ => (scoreHead C R i).symm)

theorem countColor {J : Finset Even.V} {v u : Even.V→ℕ}
    (s : Source D Y n p g) (ok : Nicely D n p C)
    (eq : ∀ i∈J,I11.pix p (u i)=v i)
    (ind : ∀ i∈J,∀ j∈J,i≠j→conflicts D (v i) (v j)=false) :
    ∑ i∈J, score C (u i) ≤ C.length := by
  induction C with
  | nil => simp [score]
  | cons R C ih =>
    have tail : Nicely D n p C := fun X mx=>ok X (by simp [mx])
    obtain ⟨small,grid⟩ := ok R (by simp)
    let K := R.map (I11.pix p)
    have sm (x) (mx : x∈K) : x<b := by
      obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mx
      exact s.hy _ (by rw [←sourceMap s]; exact List.mem_map.mpr ⟨i,List.mem_range.mpr (small _ mi),rfl⟩)
    have hit (i) (mi : i∈J.filter fun t=>u t∈R) : v i∈K :=
      List.mem_map.mpr ⟨u i,(mem_filter.mp mi).2,eq i (mem_filter.mp mi).1⟩
    have a : (J.filter fun i=>u i∈R).card≤1 := by
      apply card_le_one.mpr
      intro i mi j mj
      by_contra ne
      have t := gridSound sm sm s.hd grid _ (hit _ mi) _ (hit _ mj)
      rw [ind _ (mem_filter.mp mi).1 _ (mem_filter.mp mj).1 ne] at t
      contradiction
    simp_rw [scoreHead]
    unfold mark
    rw [sum_add_distrib,←card_filter,List.length_cons]
    exact Nat.add_comm _ _ |>.trans_le (Nat.add_le_add (ih tail) a)

theorem popBound (x q : ℕ) : pop x q≤q := by
  rw [F5.countEq,←card_filter]
  exact (card_filter_le _ _).trans (by rw [card_range])

theorem sound {J : Finset Even.V} {v u : Even.V→ℕ}
    {hide : ℕ→ℕ}
    (s : Source D Y n p g) (k16 : k≤16)
    (small : ∀ i∈List.range n,hide i<base)
    (paint : I11.paid D n p g k (pack (List.range n) hide) C)
    (rows : ∀ i∈J, u i < n ∧ I11.pix p (u i)=v i ∧ hide (u i)=0)
    (ind : ∀ i∈J,∀ j∈J,i≠j→conflicts D (v i) (v j)=false) :
    (∑ i∈J,(pop (v i) 28-10)) ≤ k := by
  simp only [I11.paid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    beq_iff_eq,sameHit] at paint
  obtain ⟨⟨len,grid⟩,vld⟩ := paint
  have ok : Nicely D n p C := grid
  have left (i : ℕ) (_ : i∈List.range n) : score C i<base :=
    (scoreBound C i).trans_lt (len.trans_lt (k16.trans_lt (by decide : 16<base)))
  let data (i : ℕ) := pop (I11.pix p i) 28-10
  have right (i : ℕ) (_ : i∈List.range n) : data i<base :=
    (Nat.sub_le _ _).trans_lt ((popBound _ _).trans_lt (by decide : 28<base))
  rw [scores ok,sourcePrice s,packOr left small,packOr right small] at vld
  have ac := unpack (fun i m=>Nat.or_lt_two_pow (n:=29) (left i m) (small i m))
    (fun i m=>Nat.or_lt_two_pow (n:=29) (right i m) (small i m)) vld
  have check (i) (mi : i∈J) : pop (v i) 28-10 = score C (u i) := by
    obtain ⟨lt,ev,none⟩ := rows i mi
    have z := ac (u i) (List.mem_range.mpr lt)
    unfold data at z
    rw [ev,none,Nat.or_zero,Nat.or_zero] at z
    exact z.symm
  rw [sum_congr rfl check]
  exact (countColor s ok (fun i mi=>(rows i mi).2.1) ind).trans len
#print axioms sound
end Bit11
