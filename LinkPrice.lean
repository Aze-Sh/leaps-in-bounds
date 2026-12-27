import StudyCore
open F5 Finset
namespace Cross13
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

/-- The i-th bit names the block encoded by i in the twelve-point ground set. -/
def InPool (f : Fin 12 → V) (m : ℕ) (Q : Family) :=
  ∀ u ∈ Q, ∃ i < 4096, m.testBit i = true ∧ rel f i = u

def mass (k : ℕ) (Q : Family) := ∑ u ∈ Q, (u.card-k)

def Refuted (m e s : ℕ) : Prop :=
  ∀ (f : Fin 12 → V), Function.Injective f → ∀ (Q : Family), apart Q →
    InPool f m Q → e ≤ mass 4 Q → s ≤ mass 3 Q → False

def high (r : ℕ) := tab 4095 12 r
def cone (b : ℕ) := tab b 12 ((pop b 12 + 4)/2)
def del (m z : ℕ) := m ^^^ (m &&& z)
def yes (m i : ℕ) := del m (tab i 12 3)
def no (m i : ℕ) := del m (1 <<< i)

variable {f : Fin 12 → V} {m s e z : ℕ} {Q : Family}
theorem delBit {i m z : ℕ} :
    (del m z).testBit i = true ↔ m.testBit i = true ∧ z.testBit i = false := by
  unfold del
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases m.testBit i <;> cases z.testBit i <;> decide

theorem highBit {i : ℕ} (le : i<4096) (k : ℕ) :
    (high k).testBit i = true ↔ k ≤ pop i 12 := by
  have small : i < 2^12 := le
  have e : i &&& 4095 = i := by
    rw [show (4095:ℕ) = 2^12-1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt small]
  rw [high,tabOk,e,and_iff_right small]

theorem sizeRel (hf : Function.Injective f) (i : ℕ) :
    (rel f i).card=pop i 12 := by rw [rel,card_image_of_injective _ hf,decSize]

theorem part (hf : Function.Injective f) {i b : ℕ} (v : (cone b).testBit i) :
    (rel f b).card+3 ≤ 2 * (rel f i ∩ rel f b).card := by
  have l := (tabOk b 12 ((pop b 12+4)/2) i).mp v
  have u : rel f i ∩ rel f b = rel f (i &&& b) := by
    rw [rel,rel,rel,← image_inter _ _ hf]
    apply congrArg (image f)
    ext j; simp [decode,Nat.testBit_and]
  rw [u,sizeRel hf,sizeRel hf]
  omega

theorem share (hf : Function.Injective f) (p : apart Q)
    {b i j : ℕ} (u : rel f i ∈ Q) (v : rel f j ∈ Q)
    (x : (cone b).testBit i) (y : (cone b).testBit j) :
    rel f i = rel f j := by
  by_contra ne
  have a := part hf x
  have c := part hf y
  have d := card_union_add_card_inter (rel f i ∩ rel f b) (rel f j ∩ rel f b)
  have h1 : ((rel f i ∩ rel f b) ∪ (rel f j ∩ rel f b)).card ≤ (rel f b).card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  have h2 : ((rel f i ∩ rel f b) ∩ (rel f j ∩ rel f b)).card ≤ 2 :=
    (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans (p _ u _ v ne)
  omega

theorem keep (hf : Function.Injective f) (a : apart Q) (d : InPool f m Q)
    {i : ℕ} (mi : rel f i ∈ Q) : InPool f (yes m i) (Q.erase (rel f i)) := by
  intro u hu
  obtain ⟨ne,mu⟩ := mem_erase.mp hu
  obtain ⟨j,b,t,rfl⟩ := d _ mu
  refine ⟨j,b,delBit.mpr ⟨t,?_⟩,rfl⟩
  have k := (passOk hf j i).mpr (a _ mu _ mi ne)
  simp only [pass,decide_eq_true_eq] at k
  apply Bool.eq_false_iff.mpr
  intro h
  have := (tabOk _ _ _ _).mp h
  omega

theorem remove (d : InPool f m Q) {i : ℕ} (mi : rel f i ∉ Q) : InPool f (no m i) Q := by
  intro u hu
  obtain ⟨j,b,t,rfl⟩ := d _ hu
  have ne : i ≠ j := by rintro rfl; exact mi hu
  exact ⟨j,b,delBit.mpr ⟨t,by simp [Nat.one_shiftLeft,Nat.testBit_two_pow,ne]⟩,rfl⟩

theorem dropMass (hf : Function.Injective f) {i r : ℕ} (u : rel f i ∈ Q) :
    mass r (Q.erase (rel f i)) + (pop i 12-r) = mass r Q := by
  simpa only [mass, sizeRel hf] using sum_erase_add Q (fun w => w.card-r) u

theorem contain {i : ℕ}
    (ok : Refuted (yes m i) (e-(pop i 12-4)) (s-(pop i 12-3)))
    (hf : Function.Injective f) (a : apart Q) (d : InPool f m Q)
    (b : e ≤ mass 4 Q) (c : s ≤ mass 3 Q) (mi : rel f i ∈ Q) : False := by
  apply ok f hf _ _ (keep hf a d mi)
  · have := dropMass (r:=4) hf mi;omega
  · have := dropMass (r:=3) hf mi;omega
  intro x mx y my
  exact a x (mem_erase.mp mx).2 y (mem_erase.mp my).2

theorem split {i : ℕ}
    (incl : Refuted (yes m i) (e-(pop i 12-4)) (s-(pop i 12-3))) (excl : Refuted (no m i) e s) :
    Refuted m e s := by
  intro f hf Q a d b c
  by_cases mi : rel f i ∈ Q
  · exact contain incl hf a d b c mi
  exact excl f hf Q a (remove d mi) b c

#print axioms split
end Cross13
