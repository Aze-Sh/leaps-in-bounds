import Move28
import CoverUnit29
open F5 Finset
namespace C29Bits
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

/-- The i-th bit names the block encoded by i in the twelve-point ground set. -/
def InPool (f : Fin 11 → V) (m : ℕ) (Q : Family) :=
  ∀ u ∈ Q, ∃ i < 2048, m.testBit i = true ∧ rel f i = u

def mass (k : ℕ) (Q : Family) := ∑ u ∈ Q, (u.card-k)

def Refuted (m e s : ℕ) : Prop :=
  ∀ (f : Fin 11 → V), Function.Injective f → ∀ (Q : Family), apart Q →
    InPool f m Q → e ≤ mass 4 Q → s ≤ mass 3 Q → False

def high (r : ℕ) := tab 2047 11 r
def cone (b : ℕ) := tab b 11 ((pop b 11 + 4)/2)
def del (m z : ℕ) := m ^^^ (m &&& z)
def yes (m i : ℕ) := del m (tab i 11 3)
def no (m i : ℕ) := del m (1 <<< i)

variable {f : Fin 11 → V} {m s e z : ℕ} {Q : Family}
theorem delBit {i m z : ℕ} :
    (del m z).testBit i = true ↔ m.testBit i = true ∧ z.testBit i = false := by
  unfold del
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases m.testBit i <;> cases z.testBit i <;> decide

theorem highBit {i : ℕ} (le : i<2048) (k : ℕ) :
    (high k).testBit i = true ↔ k ≤ pop i 11 := by
  have small : i < 2^11 := le
  have e : i &&& 2047 = i := by
    rw [show (2047:ℕ) = 2^11-1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt small]
  rw [high,tabOk,e,and_iff_right small]

theorem sizeRel (hf : Function.Injective f) (i : ℕ) :
    (rel f i).card=pop i 11 := by rw [rel,card_image_of_injective _ hf,decSize]

theorem part (hf : Function.Injective f) {i b : ℕ} (v : (cone b).testBit i) :
    (rel f b).card+3 ≤ 2 * (rel f i ∩ rel f b).card := by
  have l := (tabOk b 11 ((pop b 11+4)/2) i).mp v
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

variable {f : Fin 11 → V} {m e s k t w : ℕ} {Q : Family}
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


theorem unmarked {u : ℕ} {z : Bucket} (h : ∀ j ∈ z, pass 11 u j) :
    (z.foldr (fun j a => tab j 11 3 ||| a) 0).testBit u=false := by
  induction z with
  | nil => simp
  | cons j z ih =>
    have ok := h j List.mem_cons_self
    simp only [pass,decide_eq_true_eq] at ok
    have t := ih (fun q m => h q (List.mem_cons_of_mem _ m))
    have b : (tab j 11 3).testBit u=false := by
      apply Bool.eq_false_iff.mpr
      intro r
      have v := (tabOk _ _ _ _).mp r
      omega
    simp [Nat.testBit_or,t,b]


theorem rawPop (v n : ℕ) : C29Fast.pop v n=pop v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [C29Fast.pop,pop,ih]

theorem rawTab (v n k : ℕ) : C29Fast.tab v n k=tab v n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [C29Fast.tab,tab,ih]

theorem rawForce (f : ℕ → ℕ) (i : ℕ) : C29Fast.freeze f i=f i := by
  cases i <;> rfl

theorem rawCoat (t w) : C29Fast.coating t w=coating t w := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    simp only [C29Fast.coating,coating,C29Fast.C,rawForce,C29Fast.cone,cone,rawPop,rawTab,ih]

theorem rawYes (m i) : C29Fast.yes m i=yes m i := by
  simp only [C29Fast.yes,yes,C29Fast.block,rawForce,C29Fast.del,del,rawTab]


end C29Bits
