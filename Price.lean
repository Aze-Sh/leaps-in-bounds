import Independent
open Finset F5
namespace LP30
set_option maxHeartbeats 1400000
abbrev J := Fin 11
def degree (F : Family) (i : V) := (F.filter fun u => i ∈ u).card
def links (F : Family) (i j : V) := (F.filter fun u => i ∈ u ∧ j ∈ u).card

structure Shape (S : Finset V) (F : Family) : Prop where
  apt : apart F
  size : F.card=29
  runs : ∀ i ∈ S, 10 ≤ degree F i ∧ degree F i ≤ 12
  pairs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    links F i j ≤ 4 ∧ 33 ≤ 3 * degree F i + links F i j

inductive Term
| c (t : Bucket)
| u (i : J)
| l (i : J)
| p (i j : J)
| d (i j : J)

def bound : Term → ℕ
| .c _ => 1
| .u _ => 12
| .l _ => 19
| .p _ _ => 4
| .d _ _ => 83

def proper : Term → Bool
| .c g => g.all fun i => g.all fun j => !pass 11 i j
| .p i j | .d i j => i != j
| _ => true

def score (x : ℕ) : Term → ℕ
| .c g => if g.contains x then 1 else 0
| .u i => if x.testBit i.val then 1 else 0
| .l i => if x.testBit i.val then 0 else 1
| .p i j => if x.testBit i.val && x.testBit j.val then 1 else 0
| .d i j => if x.testBit i.val then (if x.testBit j.val then 0 else 1) else 4

def cost (f : J → V) (u : Finset V) : Term → ℕ
| .c g => if u ∈ (g.map (rel f)).toFinset then 1 else 0
| .u i => if f i ∈ u then 1 else 0
| .l i => if f i ∈ u then 0 else 1
| .p i j => if f i ∈ u ∧ f j ∈ u then 1 else 0
| .d i j => if f i ∈ u then (if f j ∈ u then 0 else 1) else 4

variable {S : Finset V} {F : Family} {f : J → V}
theorem cscore (h : Labels S f) (x : ℕ) (t : Term) : score x t ≤ cost f (rel f x) t := by
  have e (i : J) : f i ∈ rel f x ↔ x.testBit i.val = true := by
    simp [rel,mem_image,decode,h.1.eq_iff]
  cases t with
  | c g =>
    simp only [score,cost,List.contains_iff]
    split
    next a => rw [if_pos (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,a,rfl⟩))]
    next => omega
  | _ => simp only [score,cost,e,Bool.and_eq_true,le_refl]

theorem costBound (a : Shape S F) (h : Labels S f) (t : Term) (v : proper t) :
    ∑ u ∈ F, cost f u t ≤ bound t := by
  cases t with
  | c g =>
    simp only [cost,← card_filter,bound]
    apply card_le_one.mpr
    intro x mx y my
    obtain ⟨fx,rx⟩ := mem_filter.mp mx
    obtain ⟨fy,ry⟩ := mem_filter.mp my
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp rx)
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ry)
    by_contra ne
    have b := List.all_eq_true.mp (List.all_eq_true.mp v i mi) j mj
    have u := (passOk h.1 i j).mpr (a.apt _ fx _ fy ne)
    simp [u] at b
  | u i =>
    simp only [cost,← card_filter,bound]
    exact (a.runs _ (h.2 i)).2
  | l i =>
    have d := (a.runs _ (h.2 i)).1
    have s := sum_congr (s₁:=F) rfl (f:=fun u => cost f u (.l i)+cost f u (.u i))
      (g:=fun _ => 1) (by intro u _;simp only [cost];split <;> decide)
    rw [sum_add_distrib,sum_const,smul_eq_mul,a.size] at s
    have w : ∑ u ∈ F, cost f u (.u i) = degree F (f i) := by simp only [cost,degree,card_filter]
    rw [w] at s
    rw [bound]
    omega
  | p i j =>
    simp only [cost,← card_filter,bound]
    have e : f i ≠ f j := h.1.ne (by simpa [proper] using v)
    exact (a.pairs _ (h.2 i) _ (h.2 j) e).1
  | d i j =>
    have e : f i ≠ f j := h.1.ne (by simpa [proper] using v)
    have q := (a.pairs _ (h.2 i) _ (h.2 j) e).2
    have s := sum_congr (s₁:=F) rfl (f:=fun u => cost f u (.d i j)+3*cost f u (.u i)+cost f u (.p i j))
      (g:=fun _ => 4) (by intro u _;simp only [cost];grind)
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,a.size] at s
    have w : ∑ u ∈ F, cost f u (.u i) = degree F (f i) := by simp only [cost,degree,card_filter]
    have r : ∑ u ∈ F, cost f u (.p i j) = links F (f i) (f j) := by simp only [cost,links,card_filter]
    rw [w,r] at s
    rw [bound]
    omega
end LP30
