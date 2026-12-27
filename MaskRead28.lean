import MaskProof28
open Finset
namespace Mark28
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

theorem segmentIndex {Y d j x : ℕ} (h : (segment Y d j).testBit x) :
    ∃ u<j+2^d, j≤u ∧ pos Y u=x+pos Y j := by
  induction d generalizing j x with
  | zero =>
    rw [segment,show (1:ℕ)=2^0 by decide,Nat.testBit_two_pow,decide_eq_true_eq] at h
    subst x
    exact ⟨j,by simp,le_rfl,by simp⟩
  | succ d ih =>
    have old (z : (segment Y d j).testBit x) : ∃ u<j+2^(d+1), j≤u ∧ pos Y u=x+pos Y j := by
      obtain ⟨u,r,w,z⟩ := ih z
      exact ⟨u,by rw [pow_succ];omega,w,z⟩
    rw [segment] at h
    simp only [Nat.one_shiftLeft] at h
    split at h
    · exact old h
    next cmp =>
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      rcases h with a|⟨lo,b⟩
      · exact old a
      obtain ⟨u,r,w,h⟩ := ih b
      exact ⟨u,by rw [pow_succ];omega,by omega,by omega⟩

theorem totalIndex {Y d x : ℕ} (h : (totalMask Y d).testBit x) :
    ∃ j<2^d, pos Y j=x := by
  rw [totalMask,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨j,t,_,e⟩ := segmentIndex h.2
  rw [Nat.sub_add_cancel h.1] at e
  exact ⟨j,by simpa using t,e⟩

def Eligible (D x : ℕ) := ∀ a ∈ names D,∀ b ∈ names D,a < b →
  (G28.mask (x &&& (a &&& b))).card≤2

theorem safe {D x : ℕ} (v : Eligible D x) (code : ℕ) :
    (allBits D code 27).testBit x = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨_,m,⟨a,ma,b,mb,ne,rfl⟩,bound⟩ := allOk _ _ _ x bad
  rw [G28.popMask] at bound
  rcases lt_or_gt_of_ne ne with l|l
  · have := v a ma b mb l;omega
  rw [Nat.and_comm a b] at bound
  have := v b mb a ma l;omega

theorem recorded {D x r d Y code : ℕ} (h : proof 27 D code d Y r)
    (small : x<2^27) (big : r≤(G28.mask x).card) (eligible : Eligible D x) :
    ∃ j<2^d, pos Y j=x := by
  have y : (tab 134217727 27 r).testBit x = true := by
    rw [sameTab,F5.tabOk,show (134217727:ℕ)=2^27-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt small,G28.popMask]
    exact ⟨small,big⟩
  simp only [proof,beq_iff_eq] at h
  have z := congrArg (fun m : ℕ => m.testBit x) h
  apply totalIndex
  simpa [Nat.testBit_and,y,Nat.testBit_or,safe eligible] using z

theorem matchH {p : Instance} (h : complete p) :
    G28.HOK 12 p.rows (names p.D) [] := by
  simp only [complete,Bool.and_eq_true] at h
  have q := h.1.1
  simp only [G28.HOK,List.all_nil,Bool.and_true]
  exact q

theorem full {p : Instance} (h : complete p)
    (x : ℕ) (sm : x<2^27) (high : 12≤(G28.mask x).card) (good : Eligible p.D x) :
    ∃ j<2^p.d, pos p.high j=x := by
  simp only [complete,Bool.and_eq_true] at h
  exact recorded h.1.2 sm high good

theorem allHeavy {p : Instance} (h : complete p) (e : p.extra=true)
    (x : ℕ) (sm : x<2^27) (high : 11≤(G28.mask x).card) (good : Eligible p.D x) :
    ∃ j<2^p.m, pos p.both j=x := by
  simp only [complete,Bool.and_eq_true] at h
  have chk := h.2
  simp only [e,Bool.not_true,Bool.false_or] at chk
  exact recorded chk sm high good
#print axioms matchH
#print axioms full
#print axioms allHeavy
end Mark28
