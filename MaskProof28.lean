import OuterMasks28
import Out28
open Finset
namespace Mark28
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

theorem samePop v n : pop v n=F5.pop v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pop,F5.pop,ih]

theorem sameTab m n r : tab m n r=F5.tab m n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    cases r with
    | zero => rfl
    | succ t => simp only [tab,F5.tab,ih]

theorem plus {n y : ℕ} (lt : y<2^n) (m : ℕ) :
    F5.pop ((2^n+y) &&& m) (n+1) = F5.pop (y &&& m) n + if m.testBit n then 1 else 0 := by
  have z : F5.pop ((2^n+y) &&& m) n=F5.pop (y &&& m) n := by
    apply F5.lowEq
    intro j hj
    rw [Nat.testBit_two_pow_add_gt hj]
  rw [F5.pop,z,F5.lowBit,Nat.testBit_and,Nat.testBit_two_pow_add_eq,
    Nat.testBit_lt_two_pow lt]
  simp

def Describes (n r u : ℕ) (P : ℕ → Prop) :=
  ∀ x, u.testBit x=true → x<2^n ∧ ∃ m,P m ∧ r≤F5.pop (x &&& m) n

theorem glueOk {i a b r : ℕ} {P : ℕ → Prop}
    (old : Describes i r a P)
    (new : ∀ y, b.testBit y=true → y<2^i ∧
      ∃ m,P m ∧ m.testBit i=true ∧ r≤F5.pop (y &&& m) i+1) :
    Describes (i+1) r (glue i a b) P := by
  intro x t
  rw [glue,Nat.one_shiftLeft,Nat.testBit_or,Bool.or_eq_true,
    Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_or,Bool.or_eq_true] at t
  rcases t with z|⟨l,c⟩
  · obtain ⟨h,m,p,f⟩ := old _ z
    rw [pow_succ]
    exact ⟨by omega,m,p,by rw [F5.pop];omega⟩
  let y := x-2^i
  have q : x=2^i+y := (Nat.add_sub_of_le l).symm
  change a.testBit y=true ∨ b.testBit y=true at c
  rw [q,pow_succ]
  rcases c with d|d
  · obtain ⟨h,m,p,f⟩ := old _ d
    exact ⟨by omega,m,p,by rw [plus h];omega⟩
  obtain ⟨h,m,p,tj,f⟩ := new _ d
  exact ⟨by omega,m,p,by rw [plus h,tj,if_pos rfl];exact f⟩

def Common (D m : ℕ) : Prop :=
  ∃ a ∈ names D, ∃ b ∈ names D, a≠b ∧ m=a &&& b

theorem member (D i : ℕ) : column D i ∈ names D := by
  refine List.mem_map.mpr ⟨i%12,List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  simp [column]

theorem starOk {D u i j y : ℕ} (a : (star D u i j).testBit y=true) :
    y<2^j ∧ ∃ m,(Common D m ∧ m.testBit i=true) ∧ m.testBit j=true ∧
        2≤F5.pop (y &&& m) j+1 := by
  rw [star] at a
  split at a
  · simp at a
  rw [sameTab,F5.tabOk] at a
  refine ⟨a.1,?_⟩
  have t := a.2
  rw [getPair] at t
  split at t
  next h =>
    simp only [Bool.and_eq_true,bne_iff_ne] at h
    exact ⟨_,⟨⟨_,member _ _,_,member _ _,h.1.1,rfl⟩,h.1.2⟩,h.2,Nat.succ_le_succ t⟩
  simp [F5.countEq] at t

theorem pairsOk (D code i j : ℕ) :
    Describes j 2 (pairBits D code i j) (fun m => Common D m ∧ m.testBit i=true) := by
  induction j with
  | zero => simp [Describes,pairBits]
  | succ j ih =>
    rw [pairBits]
    exact glueOk ih (fun y t => starOk t)

theorem allOk (D code n : ℕ) : Describes n 3 (allBits D code n) (Common D) := by
  induction n with
  | zero => simp [Describes,allBits]
  | succ n ih =>
    rw [allBits]
    apply glueOk ih
    intro y t
    obtain ⟨l,m,⟨p,r⟩,q⟩ := pairsOk D code n n y t
    exact ⟨l,m,p,r,Nat.succ_le_succ q⟩

#print axioms allOk
end Mark28
