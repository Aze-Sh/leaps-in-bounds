import CoverMachine29
import CoverBits29
open F5 Finset
namespace Cov29
set_option maxHeartbeats 2600000
set_option maxRecDepth 23000
variable {X : Finset V} {F Q T : Family} {f : Fin 11 → V}
  {k a b L v : ℕ} {t : Bool} {db : Vault}

structure Scene (f : Fin 11 → V) (F Q T : Family) (k : ℕ) (t : Bool) (L a b : ℕ) : Prop where
  history : ∀ j<28-(k+count3 t),rel f (extract L j) ∈ F
  four : ∀ u∈Q,u∈F ∧ u.card=4
  three : ∀ u∈T,u∈F ∧ u.card=3
  fq : Q.card=k
  ft : T.card=count3 t
  q : C29Bits.InPool f a Q
  r : C29Bits.InPool f b T

theorem extendZero (u : v<4096) : extract (extend L v) 0=v := by
  rw [extract,extend,mul_zero,Nat.shiftRight_zero,Nat.shiftLeft_eq]
  rw [show (4095:ℕ)=2^12-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt u]

theorem extendSucc (u : v<4096) (i : ℕ) : extract (extend L v) i.succ=extract L i := by
  have d : extend L v >>> 12=L := by
    rw [extend,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,mul_comm L (2^12),
      Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt u,zero_add]
  rw [extract,extract,Nat.mul_succ,add_comm (12*i),Nat.shiftRight_add,d]

theorem advance {s : ℕ} (haveL : ∀ i<28-(s+1),rel f (extract L i) ∈ F)
    (sm : v<4096) (fresh : rel f v∈F) :
    ∀ j<28-s,rel f (extract (extend L v) j) ∈ F := by
  intro i le
  cases i with
  | zero => rw [extendZero sm];exact fresh
  | succ j => rw [extendSucc sm];exact haveL j (by omega)

theorem shrink (hf : Labels X f) (d : Pass28.Data 11 X F)
    (z : Scene f F Q T k t L a b) (m : rel f v∈Q) :
    C29Bits.InPool f (after3 t b v) T := by
  intro y my
  obtain ⟨j,l,w,e⟩ := z.r _ my
  have h := z.four _ m
  have p := z.three _ my
  have ne : y≠rel f v := by intro q;have := congrArg Finset.card q;omega
  cases t with
  | false =>
    have h0 : T.card=0 := z.ft
    have h1 : 0<T.card := card_pos.mpr ⟨_,my⟩
    omega
  | true =>
    have ok := (F5.passOk hf.1 j v).mpr (by rw [e];exact d.ap _ p.1 _ h.1 ne)
    simp only [pass,decide_eq_true_eq] at ok
    refine ⟨j,l,?_,e⟩
    rw [after3,if_pos rfl,C29Bits.rawYes]
    apply C29Bits.delBit.mpr
    refine ⟨w,Bool.eq_false_iff.mpr ?_⟩
    intro bad
    have := (F5.tabOk _ _ _ _).mp bad
    omega

theorem plusFour (hf : Labels X f) (d : Pass28.Data 11 X F) (sm : v<4096)
    (z : Scene f F Q T (k+1) t L a b) (m : rel f v∈Q) :
    Scene f F (Q.erase (rel f v)) T k t (extend L v) (C29Fast.yes a v) (after3 t b v) := by
  have sub : apart Q := fun i mi j mj => d.ap i (z.four i mi).1 j (z.four j mj).1
  refine ⟨advance (fun i l => z.history i (by omega)) sm (z.four _ m).1,
    (fun _ h => z.four _ (mem_erase.mp h).2),z.three,?_,z.ft,?_,shrink hf d z m⟩
  · rw [card_erase_of_mem m,z.fq];simp
  rw [C29Bits.rawYes]
  exact C29Bits.keep hf.1 sub z.q m

theorem plusThree (sm : v<4096)
    (z : Scene f F Q T 0 true L a b) (m : rel f v∈T) :
    Scene f F Q ∅ 0 false (extend L v) a 0 := by
  refine ⟨advance z.history sm (z.three _ m).1,z.four,?_,z.fq,rfl,z.q,?_⟩
  · simp
  intro i mi;contradiction

theorem linkNo (m v : ℕ) : C29Fast.no m v=C29Bits.no m v := rfl

theorem skip4 (z : Scene f F Q T k t L a b) (m : rel f v∉Q) :
    Scene f F Q T k t L (C29Fast.no a v) b :=
  ⟨z.history,z.four,z.three,z.fq,z.ft,C29Bits.remove z.q m,z.r⟩

theorem skip3 (z : Scene f F Q T k t L a b) (m : rel f v∉T) :
    Scene f F Q T k t L a (C29Fast.no b v) :=
  ⟨z.history,z.four,z.three,z.fq,z.ft,z.q,C29Bits.remove z.r m⟩

#print axioms plusFour
end Cov29
