import I11
import Tiled28
import Bundle28
open Finset Quick
open F5 (Bucket Bins conflicts has3 pop)
open Even (Legal Firm Passes Reward Small)
namespace Bit11
set_option maxHeartbeats 120000
set_option maxRecDepth 20000
variable {D Y R : Bucket} {C : Bins} {n p g r w k : ℕ}

theorem samePop (v n : ℕ) : I11.pop v n=F5.pop v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [I11.pop,F5.pop,ih]

theorem sameStack (m : ℕ) (Y : Bucket) : I11.stack m Y = Quick.stack m Y := by
  induction Y with
  | nil => rfl
  | cons x xs ih => rw [I11.stack,Quick.stack,ih]

theorem sameHit (D L K : Bucket) : I11.allHit D L K=Quick.allHit D L K := by
  simp only [I11.allHit,Quick.allHit,I11.common,Quick.common,sameStack,oneGrid]
  rfl

theorem packMap {α β : Type} (L : List α) (f : α→β) (g : β→ℕ) :
    pack (L.map f) g = pack L (fun i=>g (f i)) := by simp only [pack,List.map_map];rfl

theorem pixStack (small : ∀ x∈Y,x<b) :
    (List.range Y.length).map (I11.pix (I11.stack 1 Y))=Y := by
  induction Y with
  | nil => rfl
  | cons x X ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp small
    have e : I11.stack 1 (x::X)=x+I11.stack 1 X*base := by
      rw [I11.stack,Nat.shiftLeft_eq];rfl
    have h : (x+I11.stack 1 X*base)%base=x := by
      rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (u.trans (by decide : b<base))]
    have q : (x+I11.stack 1 X*base) >>> 29=I11.stack 1 X := by
      rw [Nat.shiftRight_eq_div_pow,show 2^29=base by decide,mul_comm _ base,
        Nat.add_mul_div_left _ _ (by decide : 0<base),Nat.div_eq_of_lt (u.trans (by decide : b<base)),zero_add]
    have shift (i : ℕ) : I11.pix (I11.stack 1 (x::X)) i.succ=I11.pix (I11.stack 1 X) i := by
      rw [I11.pix,I11.pix,Nat.mul_succ,add_comm (29*i),Nat.shiftRight_add,e,q]
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    refine congrArg₂ List.cons ?_ ?_
    · rw [I11.pix,e,mul_zero,Nat.shiftRight_zero,show I11.b=2^28 by decide,
        Nat.and_two_pow_sub_one_eq_mod,show 2^28=b by decide,
        show base=2*b by decide,←mul_assoc,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt u]
    rw [show I11.pix (I11.stack 1 (x::X)) ∘ Nat.succ=I11.pix (I11.stack 1 X) from funext shift]
    exact ih v

theorem oneFlag (j : ℕ) (lt : j<n) :
    (1 <<< (29*j))=pack (List.range n) (fun i=>if i=j then 1 else 0) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ_eq_map,packCons,packMap]
    cases j with
    | zero =>
      simp only [Nat.succ_ne_zero,if_false,packUnit]
      simp
    | succ j =>
      simp only [show (0:ℕ)≠j.succ by omega,if_false,Nat.succ.injEq,zero_add]
      rw [←ih j (by omega),Nat.mul_succ,Nat.one_shiftLeft,Nat.one_shiftLeft,pow_add]
      rfl

def mark (R : Bucket) (i : ℕ) := if i∈R then 1 else 0

theorem flagsPack (tight : ∀ j∈R,j<n) :
    I11.flags R=pack (List.range n) (mark R) := by
  induction R with
  | nil =>
    unfold mark
    simp only [List.not_mem_nil,if_false,packUnit,Nat.mul_zero]
    rfl
  | cons j L ih =>
    obtain ⟨hj,ht⟩ := List.forall_mem_cons.mp tight
    rw [I11.flags,List.foldr_cons,oneFlag j hj,←show I11.flags L=L.foldr
        (fun i u => (1 <<< (29*i)) ||| u) 0 from rfl,ih ht]
    rw [packOr (by intro i _;split <;> decide) (by intro i _;unfold mark;split <;> decide)]
    apply packCongr
    intro i _
    unfold mark
    by_cases p : i=j
    · subst i;by_cases d : j∈L <;> simp [d]
    simp [p]
#print axioms flagsPack
end Bit11
