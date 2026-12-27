import Two5
open Finset Z R2
namespace F5
abbrev Bucket := List ℕ
abbrev Bins := List Bucket
def mask (x : ℕ) := (range 28).filter fun i => x.testBit i
def strip (x : ℕ) := x &&& (x-1)
def has3 (x : ℕ) := decide (0 < strip (strip x))
theorem stripLess {x : ℕ} (b : x < 2^28) (p : 0 < x) :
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
  by_cases h : i < 28
  · have e : x.testBit i = true → (strip x).testBit i = true :=
      fun t => (mem_filter.mp (a (mem_filter.mpr ⟨mem_range.mpr h,t⟩))).2
    simp [strip,Nat.testBit_and] at e ⊢
    grind
  have u : x < 2^i := lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow u,Nat.testBit_lt_two_pow (l.trans u)]
theorem large {x : ℕ} (b : x < 2^28) (p : has3 x) : 3 ≤ (mask x).card := by
  have q : 0 < strip (strip x) := of_decide_eq_true p
  have l (v : ℕ) : strip v ≤ v := Nat.and_le_left
  have f := stripLess b (q.trans_le ((l _).trans (l _)))
  have g := stripLess ((l _).trans_lt b) (q.trans_le (l _))
  have t := stripLess ((l _).trans_lt ((l _).trans_lt b)) q
  omega

def conflicts (D : Bucket) (x y : ℕ) := D.any fun z => has3 (x &&& y &&& z)
def valid (D : Bucket) (G : Bins) :=
  D.all (fun z => decide (z < 268435456)) &&
  G.all (fun L => L.all fun x => L.all (conflicts D x))

def Fits (S : Finset V) (A : M) (i : V) (e : ℕ → V) (D : Bucket) (G : Bins) : Prop :=
  Set.InjOn e (↑(range 28) : Set ℕ) ∧
  (∀ z ∈ D, ∃ j ∈ S, (mask z).image e ⊆ out A i j) ∧
  ∀ j ∈ Sᶜ, 12 ≤ (out A i j).card → (out A i j).card ≤ 12 ∧
    ∃ L ∈ G, ∃ x ∈ L, (mask x).image e ⊆ out A i j

theorem limitOutside {S : Finset V} {A : M} {i : V} {e : ℕ → V} {D : Bucket} {G : Bins}
    (f : Free A) (c : valid D G) (t : Fits S A i e D G) :
    extra A i S ≤ 29-S.card+G.length := by
  obtain ⟨inj,inner,outer⟩ := t
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at c
  let J := Sᶜ.filter (fun j => 12 ≤ (out A i j).card)
  have h (j) (m : j ∈ J) := (outer j (mem_filter.mp m).1 (mem_filter.mp m).2).2
  choose! g mg xs using h
  have n : J.card ≤ G.toFinset.card := by
    apply card_le_card_of_injOn g (fun j mj => List.mem_toFinset.mpr (mg j mj))
    intro j mj k mk eq
    by_contra ne
    obtain ⟨x,mx,px⟩ := xs j mj
    obtain ⟨y,my,py⟩ := xs k mk
    rw [← eq] at my
    obtain ⟨z,mz,v⟩ := List.any_eq_true.mp (show conflicts D x y from c.2 (g j) (mg j mj) x mx y my)
    obtain ⟨r,mr,pr⟩ := inner z mz
    have l := large (Nat.and_lt_two_pow _ (show z < 2^28 from c.1 _ mz)) v
    have s : (mask (x &&& y &&& z)).image e ⊆ out A i j ∩ out A i k ∩ out A i r := by
      intro b mb
      obtain ⟨a,ma,rfl⟩ := mem_image.mp mb
      simp only [mask,mem_filter,Nat.testBit_and,Bool.and_eq_true] at ma
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨px (mem_image_of_mem e (mem_filter.mpr ⟨ma.1,ma.2.1.1⟩)),
        py (mem_image_of_mem e (mem_filter.mpr ⟨ma.1,ma.2.1.2⟩))⟩,
        pr (mem_image_of_mem e (mem_filter.mpr ⟨ma.1,ma.2.2⟩))⟩
    have w := (card_le_card s).trans (triple A f i j k r ne
      (ne_of_mem_of_not_mem mr (mem_compl.mp (mem_filter.mp mj).1)).symm
      (ne_of_mem_of_not_mem mr (mem_compl.mp (mem_filter.mp mk).1)).symm)
    rw [card_image_of_injOn (inj.mono (show mask (x &&& y &&& z) ⊆ range 28 from filter_subset _ _))] at w
    omega
  have a := sum_le_sum (s:=Sᶜ) (f:=fun j => (out A i j).card-10)
    (g:=fun j => 1+if 12 ≤ (out A i j).card then 1 else 0) (by
      intro j mj
      split
      next b => have := (outer j mj b).1;omega
      next => omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_compl,Fintype.card_fin,← card_filter] at a
  change extra A i S ≤ (29-S.card)*1+J.card at a
  have := G.toFinset_card_le
  omega
end F5
