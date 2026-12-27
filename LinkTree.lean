import LinkCover
open F5 Finset
namespace Cross13
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200

def left (w : ℕ) := (w >>> 32) &&& ((1 <<< ((w >>> 12) &&& 1048575))-1)
def right (w : ℕ) := w >>> (32 + ((w >>> 12) &&& 1048575))

/-- A packed decision tree. The two terminal opcodes are covers for E or S.
    The pivot is a twelve-bit block, followed by a twenty-bit subprogram length.
    No well-formedness assumption on the program is necessary for soundness. -/
def test : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | d+1, m, e, s, w =>
    let i := w &&& 4095
    if i == 0 then sealed m 4 e (w >>> 12)
    else if i == 1 then sealed m 3 s (w >>> 12)
    else
      test d (yes m i) (e-(pop i 12-4)) (s-(pop i 12-3)) (left w) &&
      test d (no m i) e s (right w)

theorem sound {d m e s w} (ok : test d m e s w) : Refuted m e s := by
  induction d generalizing m e s w with
  | zero => simp [test] at ok
  | succ d ih =>
    rw [test] at ok
    split_ifs at ok
    · exact enoughE ok
    · exact enoughS ok
    rw [Bool.and_eq_true] at ok
    exact split (ih ok.1) (ih ok.2)

def pool (k : ℕ) (z : Bucket) : ℕ :=
  del (del (high 4) (high (k+1))) (z.foldr (fun u a => tab u 12 3 ||| a) 0)

theorem unmarked {u : ℕ} {z : Bucket} (h : ∀ j ∈ z, pass 12 u j) :
    (z.foldr (fun j a => tab j 12 3 ||| a) 0).testBit u=false := by
  induction z with
  | nil => simp
  | cons j z ih =>
    have ok := h j List.mem_cons_self
    simp only [pass,decide_eq_true_eq] at ok
    have t := ih (fun q m => h q (List.mem_cons_of_mem _ m))
    have b : (tab j 12 3).testBit u=false := by
      apply Bool.eq_false_iff.mpr
      intro r
      have v := (tabOk _ _ _ _).mp r
      omega
    simp [Nat.testBit_or,t,b]

theorem assign {X : Finset V} {F Q : Family} {z : Bucket} {k : ℕ}
    {f : Fin 12 → V} (hf : Labels X f) (hx : X.card=12)
    (d : ∀ u ∈ Q,u ⊆ X ∧ 4≤u.card ∧ u.card≤k)
    (co : ∀ u ∈ Q, ∀ v ∈ F, (u ∩ v).card ≤ 2) (r : already f F z) :
    InPool f (pool k z) Q := by
  intro u mu
  obtain ⟨l,b,c⟩ := d u mu
  obtain ⟨i,mi,eq⟩ := mkLabel hf hx l rfl
  have mi' := List.mem_filter.mp mi
  have bound : i<4096 := List.mem_range.mp mi'.1
  have size := beq_iff_eq.mp mi'.2
  change pop i 12=u.card at size
  refine ⟨i,bound,delBit.mpr ⟨delBit.mpr ⟨(highBit bound _).mpr (by omega),?_⟩,?_⟩,eq⟩
  · apply Bool.eq_false_iff.mpr
    intro x
    have := (highBit bound _).mp x
    omega
  apply unmarked
  intro j mj
  apply (passOk hf.1 _ _).mpr
  rw [eq]
  exact co _ mu _ (r _ mj)

theorem atRow {X : Finset V} {F Q : Family} {z : Bucket} {k e s : ℕ}
    (cert : Refuted (pool k z) e s) (hx : X.card=12)
    (d : ∀ u ∈ Q,u ⊆ X ∧ 4≤u.card ∧ u.card≤k) (ap : apart Q)
    (co : ∀ u ∈ Q, ∀ v ∈ F, (u ∩ v).card ≤ 2)
    (r : Present 12 X F z) (a : e ≤ mass 4 Q) (b : s ≤ mass 3 Q) : False := by
  obtain ⟨f,hf,p⟩ := r
  exact cert f hf.1 Q ap (assign hf hx d co p) a b

#print axioms atRow
#print axioms sound
end Cross13
