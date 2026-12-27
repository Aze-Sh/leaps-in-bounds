import CoverScene29
import CoverExchange29
open F5 Finset
namespace Cov29
set_option maxHeartbeats 2600000
set_option maxRecDepth 23000
variable {X : Finset V} {F Q T : Family} {f : Fin 11 → V}
  {k a b L v : ℕ} {t : Bool} {db : Vault}

def Claim (db : Vault) (X : Finset V) (F : Family) : Prop :=
  Listed 11 X F (contents db) ∨ ∃ L j, weak L j = true ∧ Present 11 X F (tile L)

def Solved (db : Vault) (k : ℕ) (t : Bool) (L a b : ℕ) :=
  ∀ ⦃X : Finset V⦄ ⦃f : Fin 11 → V⦄ ⦃F Q T : Family⦄,
    Labels X f → Pass28.Data 11 X F → Scene f F Q T k t L a b → Claim db X F

theorem split4 (sm : v<4096)
    (l : Solved db k t (extend L v) (C29Fast.yes a v) (after3 t b v))
    (r : Solved db (k+1) t L (C29Fast.no a v) b) :
    Solved db (k+1) t L a b := by
  intro X f F Q T hf d z
  by_cases m : rel f v ∈ Q
  · exact l hf d (plusFour hf d sm z m)
  exact r hf d (skip4 z m)

theorem split3 (sm : v<4096)
    (l : Solved db 0 false (extend L v) a 0)
    (r : Solved db 0 true L a (C29Fast.no b v)) :
    Solved db 0 true L a b := by
  intro X f F Q T hf d z
  by_cases m : rel f v ∈ T
  · exact l hf d (plusThree sm z m)
  exact r hf d (skip3 z m)

theorem useColor {w}
    (h : (if k==0 then t && (b==0) else a &&& C29Fast.coating (k-1) w == a) = true) :
    Solved db k t L a b := by
  intro X f F Q T hf d z
  split at h
  next e =>
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    have c := z.ft
    rw [h.1] at c
    obtain ⟨u,mu⟩ := card_pos.mp (show 0<T.card by simpa [c,count3])
    obtain ⟨_,_,bad,_⟩ := z.r _ mu
    simp [h.2] at bad
  next e =>
    have p : k≠0 := by simpa using e
    have bound : Q.card≤k-1 := by
      apply C29Bits.classBound (w:=w) hf.1
        (fun u mu v mv => d.ap _ (z.four _ mu).1 _ (z.four _ mv).1)
      intro u mu
      obtain ⟨i,hi,q,g⟩ := z.q u mu
      have r := congrArg (fun y : ℕ => y.testBit i) (beq_iff_eq.mp h)
      refine ⟨i,hi,?_,g⟩
      simpa [Nat.testBit_and,C29Bits.rawCoat,q] using r
    rw [z.fq] at bound
    omega

theorem useKey {p q order i : ℕ} (s : i<4096)
    (ok : retag L (db i) p q order) : Solved db 0 false L a b := by
  intro X f F Q T hf _ z
  exact Or.inl ⟨tile (db i),List.mem_map.mpr ⟨i,List.mem_range.mpr s,rfl⟩,
    exchange ok hf z.history⟩

theorem rejectLeaf {j : ℕ} (poor : weak L j) : Solved db 0 false L a b := by
  intro X f F Q T hf _ z
  refine Or.inr ⟨L,j,poor,f,hf,?_⟩
  intro y my
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp my
  exact z.history i (List.mem_range.mp mi)

theorem chunk {d w} (h : prove db d k t L a b w) : Solved db k t L a b := by
  induction d generalizing k t L a b w with
  | zero => simp [prove] at h
  | succ d ih =>
    rw [prove] at h
    split at h
    · exact useColor h
    split at h
    · simp only [Bool.and_eq_true,beq_iff_eq] at h
      have e : k=0 := h.1.1
      have q : t=false := by simpa using h.1.2
      subst k;subst t
      exact rejectLeaf h.2
    split at h
    · simp only [Bool.and_eq_true,beq_iff_eq] at h
      have e : k=0 := h.1.1
      have q : t=false := by simpa using h.1.2
      subst k;subst t
      exact useKey (Nat.lt_succ_of_le Nat.and_le_right) h.2
    split at h
    next m =>
      simp only [Bool.and_eq_true] at h
      have e : k=0 := by simpa using m
      subst k
      have z := h.1.1
      subst t
      exact split3 (v:=w &&& 4095) (Nat.lt_succ_of_le Nat.and_le_right) (ih h.1.2) (ih h.2)
    next m =>
      rw [Bool.and_eq_true] at h
      have e : k≠0 := by simpa using m
      cases k with
      | zero => contradiction
      | succ k => exact split4 (v:=w &&& 4095) (Nat.lt_succ_of_le Nat.and_le_right) (ih h.1) (ih h.2)

theorem route (h : Routed db k t L a b) : Solved db k t L a b := by
  induction h with
  | test v => exact chunk v
  | four sm _ _ l r => exact split4 sm l r
#print axioms route
end Cov29
