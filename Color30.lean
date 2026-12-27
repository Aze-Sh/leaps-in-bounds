import Screen30
open Finset Z R2
namespace G30
open F5 (Bucket Bins pop)
set_option maxHeartbeats 1800000
def strip (x : ℕ) := x &&& (x-1)
def has3 (x : ℕ) := decide (0 < strip (strip x))
theorem stripLess {x : ℕ} (b : x < 2^29) (p : 0 < x) :
    (mask (strip x)).card < (mask x).card := by
  have l : strip x < x := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  apply card_lt_card
  constructor
  · intro i m
    simp [mask,strip,Nat.testBit_and] at m ⊢
    exact ⟨m.1,m.2.1⟩
  intro a
  apply l.ne
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 29
  · have e : x.testBit i = true → (strip x).testBit i = true :=
      fun t => (mem_filter.mp (a (mem_filter.mpr ⟨mem_range.mpr h,t⟩))).2
    simp [strip,Nat.testBit_and] at e ⊢
    grind
  have u : x < 2^i := lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow u,Nat.testBit_lt_two_pow (l.trans u)]

theorem large {x : ℕ} (b : x < 2^29) (p : has3 x) : 3 ≤ (mask x).card := by
  have q : 0 < strip (strip x) := of_decide_eq_true p
  have l (v : ℕ) : strip v ≤ v := Nat.and_le_left
  have f := stripLess b (q.trans_le ((l _).trans (l _)))
  have g := stripLess ((l _).trans_lt b) (q.trans_le (l _))
  have t := stripLess ((l _).trans_lt ((l _).trans_lt b)) q
  omega

def conflicts (D : Bucket) (x y : ℕ) := D.any fun z => has3 (x &&& y &&& z)
def safe (D : Bucket) (L : Bucket) := L.all fun x => L.all (conflicts D x)
def pays (Y : Bucket) (G : Bins) :=
  Y.all fun x => decide (pop x 29 ≤ 11 + (G.filter (fun L => L.contains x)).length)

theorem totalColors (J : Finset Pt) (g : Pt → ℕ) (G : Bins)
    (h : ∀ L ∈ G, ∀ x ∈ J, ∀ y ∈ J, g x ∈ L → g y ∈ L → x=y) :
    (∑ x ∈ J, (G.filter (fun L => L.contains (g x))).length) ≤ G.length := by
  induction G with
  | nil => simp
  | cons L ls ih =>
    have b := ih (by intro t mt;exact h _ (by simp [mt]))
    have c : (J.filter (fun x => L.contains (g x))).card ≤ 1 := by
      apply card_le_one.mpr
      intro x mx y my
      obtain ⟨u,e⟩ := mem_filter.mp mx
      obtain ⟨v,f⟩ := mem_filter.mp my
      exact h L (by simp) x u y v (List.contains_iff.mp e) (List.contains_iff.mp f)
    have e (x) : ((L::ls).filter (fun H => H.contains (g x))).length =
        (ls.filter (fun H => H.contains (g x))).length + if L.contains (g x) then 1 else 0 := by
      rw [List.filter_cons]
      split <;> simp_all only [if_pos,if_neg,List.length_cons,Nat.add_zero]
    simp_rw [e]
    rw [sum_add_distrib,← card_filter,List.length_cons]
    omega

def Weigh (D Y : Bucket) (G : Bins) : Prop :=
    (∀ z ∈ D, z < 2^29) ∧ (∀ L ∈ G, safe D L) ∧ pays Y G
theorem colorLimit {S : Finset Pt} {A : Mat30} {i : Pt} {e : ℕ → Pt}
    {D Y : Bucket} {G : Bins}
    (f : Free A) (cert : Weigh D Y G) (inj : Set.InjOn e (↑(range 29) : Set ℕ))
    (inner : ∀ z ∈ D, ∃ j ∈ S, (mask z).image e ⊆ out A i j)
    (outer : ∀ j ∈ Sᶜ, 12 ≤ (out A i j).card → ∃ x ∈ Y, (mask x).image e = out A i j) :
    extra A i S ≤ 30-S.card+G.length := by
  let J := Sᶜ.filter (fun j => 12 ≤ (out A i j).card)
  have h (j) (m : j ∈ J) := outer j (mem_filter.mp m).1 (mem_filter.mp m).2
  choose! g mg pr using h
  have cap (L) (mL : L ∈ G) (j) (mj : j ∈ J) (k) (mk : k ∈ J) (a : g j ∈ L)
      (b : g k ∈ L) : j=k := by
    by_contra ne
    have q := cert.2.1 L mL
    have hit := List.all_eq_true.mp (List.all_eq_true.mp q _ a) _ b
    obtain ⟨z,mz,v⟩ := List.any_eq_true.mp (show conflicts D (g j) (g k) from hit)
    obtain ⟨r,mr,w⟩ := inner z mz
    have l := large (Nat.and_lt_two_pow _ (cert.1 _ mz)) v
    have s : (mask (g j &&& g k &&& z)).image e ⊆ out A i j ∩ out A i k ∩ out A i r := by
      rw [← pr j mj,← pr k mk]
      intro y my
      obtain ⟨t,mt,rfl⟩ := mem_image.mp my
      simp only [mask,mem_filter,Nat.testBit_and,Bool.and_eq_true] at mt
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨mem_image_of_mem e (mem_filter.mpr ⟨mt.1,mt.2.1.1⟩),
        mem_image_of_mem e (mem_filter.mpr ⟨mt.1,mt.2.1.2⟩)⟩,
        w (mem_image_of_mem e (mem_filter.mpr ⟨mt.1,mt.2.2⟩))⟩
    have t := (card_le_card s).trans (triple A f i j k r ne
      (ne_of_mem_of_not_mem mr (mem_compl.mp (mem_filter.mp mj).1)).symm
      (ne_of_mem_of_not_mem mr (mem_compl.mp (mem_filter.mp mk).1)).symm)
    rw [card_image_of_injOn (inj.mono (show mask (g j &&& g k &&& z) ⊆ range 29 from filter_subset _ _))] at t
    omega
  have c := totalColors J g G cap
  have z := sum_le_sum (s:=Sᶜ) (f:=fun j => (out A i j).card-10)
    (g:=fun j => 1+if 12 ≤ (out A i j).card then (G.filter fun L => L.contains (g j)).length else 0) (by
      intro j mj
      split
      next b =>
        have m : j ∈ J := mem_filter.mpr ⟨mj,b⟩
        have t := of_decide_eq_true (List.all_eq_true.mp cert.2.2 _ (mg j m))
        rw [popMask,← card_image_of_injOn (s:=mask (g j))
          (inj.mono (show mask (g j) ⊆ range 29 from filter_subset _ _)),pr j m] at t
        omega
      next => omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_compl,Fintype.card_fin,← sum_filter,mul_one] at z
  exact z.trans (Nat.add_le_add_left c _)
end G30
