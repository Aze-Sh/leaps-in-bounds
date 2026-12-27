import LinkPrice
open F5 Finset
namespace Cross13
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200

/-- A 12-bit label b covers every allowed block meeting b in more
    than half of b plus one. Two such blocks share at least three points. -/
def coating : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, w => cone (w &&& 4095) ||| coating t (w >>> 12)

def keys : ℕ → ℕ → Bucket
  | 0, _ => []
  | t+1, w => (w &&& 4095)::keys t (w >>> 12)

theorem width (t w : ℕ) : (keys t w).length=t := by
  induction t generalizing w <;> simp_all [keys]

theorem openCoat {i t w : ℕ} (h : (coating t w).testBit i) :
    ∃ b ∈ keys t w, (cone b).testBit i = true := by
  induction t generalizing w with
  | zero => simp [coating] at h
  | succ t ih =>
    rw [coating,Nat.testBit_or,Bool.or_eq_true] at h
    rw [keys]
    rcases h with l|r
    · exact ⟨_,List.mem_cons_self ..,l⟩
    obtain ⟨j,mj,v⟩ := ih r
    exact ⟨j,List.mem_cons_of_mem _ mj,v⟩

variable {f : Fin 12 → V} {m e s k t w : ℕ} {Q : Family}
theorem classBound (hf : Function.Injective f) (a : apart Q)
    (h : InPool f (coating t w) Q) : Q.card ≤ t := by
  have g (u) (hu : u ∈ Q) : ∃ b ∈ (keys t w).toFinset, ∃ i, rel f i=u ∧ (cone b).testBit i = true := by
    obtain ⟨i,b,v,f⟩ := h u hu
    obtain ⟨j,mj,jt⟩ := openCoat v
    exact ⟨j,List.mem_toFinset.mpr mj,i,f,jt⟩
  choose! tag good data using g
  have r : Q.card ≤ (keys t w).toFinset.card := by
    apply card_le_card_of_injOn tag good
    intro x mx y my eq
    obtain ⟨i,e,hx⟩ := data x mx
    obtain ⟨j,g,hy⟩ := data y my
    rw [← eq] at hy
    rw [← e,← g]
    exact share hf a (e.symm ▸ mx) (g.symm ▸ my) hx hy
  exact r.trans ((List.toFinset_card_le _).trans (width t w).le)

def sealed (m k n w : ℕ) :=
  decide (0 < n) && (m &&& high (k+2) == 0) &&
  ((m &&& high (k+1)) &&& coating (n-1) w == m &&& high (k+1))

theorem tooSmall (hf : Function.Injective f) (a : apart Q) (d : InPool f m Q)
    (h : sealed m k t w) : mass k Q < t := by
  simp only [sealed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have cap (u) (mu : u ∈ Q) : u.card ≤ k+1 := by
    obtain ⟨i,b,q,rfl⟩ := d _ mu
    have r := congrArg (fun z : ℕ => z.testBit i) h.1.2
    simp only [Nat.testBit_and,q,Bool.true_and,Nat.zero_testBit] at r
    rw [sizeRel hf]
    by_contra! ne
    have := (highBit b (k+2)).mpr (by omega)
    simp_all
  let P := Q.filter fun u => k+1≤u.card
  have eq : mass k Q=P.card := by
    unfold mass P
    rw [card_filter]
    apply sum_congr rfl
    intro u mu
    have := cap _ mu
    split <;> omega
  have mem : InPool f (coating (t-1) w) P := by
    intro u mu
    obtain ⟨l,g⟩ := mem_filter.mp mu
    obtain ⟨i,b,q,rfl⟩ := d _ l
    rw [sizeRel hf] at g
    have r := congrArg (fun z : ℕ => z.testBit i) h.2
    have v := (highBit b (k+1)).mpr g
    refine ⟨i,b,?_,rfl⟩
    simpa [Nat.testBit_and,q,v] using r
  have p : apart P := fun u mu v mv =>
    a u (mem_filter.mp mu).1 v (mem_filter.mp mv).1
  have : P.card ≤ t-1 := classBound hf p mem
  omega

theorem enoughE {w : ℕ} (h : sealed m 4 e w) : Refuted m e s := by
  intro f hf Q a d b _
  exact (tooSmall hf a d h).not_ge b
theorem enoughS {w : ℕ} (h : sealed m 3 s w) : Refuted m e s := by
  intro f hf Q a d _ b
  exact (tooSmall hf a d h).not_ge b

#print axioms enoughS
end Cross13
