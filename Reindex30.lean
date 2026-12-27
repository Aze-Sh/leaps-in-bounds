import Final30
import End123
open Finset Z R2
namespace Mark
abbrev V := Fin 29
abbrev P := Fin 30
abbrev M := Mat 30
set_option maxHeartbeats 1600000

theorem fixIndex {X : Finset V} {I : Finset P} {B : P → Finset V}
    (h : Pack X I B) (hi : I.card=29) :
    ∃ D : V → Finset V, Pack X univ D ∧ weight univ D = weight I B ∧
      univ.image D = I.image B ∧ ∀ x, load univ D x = load I B x := by
  let e : V ≃ I := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hi])).symm
  let D (i : V) := B (e i).val
  have sum (f : P → ℕ) : ∑ i, f (e i).val = ∑ i ∈ I,f i := by
    exact (e.sum_comp (fun a => f a.val)).trans (sum_coe_sort I f)
  refine ⟨D,⟨?_,?_⟩,sum (fun i => (B i).card),?_,?_⟩
  · intro i _
    exact h.sub _ (e i).property
  · intro i _ j _ ne
    exact h.meet _ (e i).property _ (e j).property fun q => ne (e.injective (Subtype.ext q))
  · ext s
    constructor
    · intro m
      obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact mem_image_of_mem _ (e i).property
    intro m
    obtain ⟨i,mi,rfl⟩ := mem_image.mp m
    obtain ⟨j,mj⟩ := e.surjective ⟨i,mi⟩
    exact mem_image.mpr ⟨j,mem_univ _,by simp [D,mj]⟩
  intro x
  unfold load
  rw [card_filter,card_filter]
  exact sum (fun i => if x ∈ B i then 1 else 0)

theorem small12 {X I : Finset V} {B : V → Finset V}
    (h : Pack X I B) (hx : X.card=12) (hi : I.card=29) (w : 127 ≤ weight I B) :
    ∀ i ∈ I, (B i).card ≤ 5 := by
  have t := (tw h hx (by omega) hi.le).1
  obtain ⟨j,mj,small⟩ : ∃ j ∈ I, (B j).card ≤ 4 := by
    by_contra! no
    have u := sum_le_sum (s:=I) (f:=fun _ => 5) (g:=fun i => (B i).card) (fun i mi => no i mi)
    rw [sum_const,smul_eq_mul,hi] at u
    unfold weight at t
    omega
  have c : (I.erase j).card=28 := by rw [card_erase_of_mem mj,hi]
  have v : (B j).card+weight (I.erase j) B=weight I B := add_sum_erase I (fun i => (B i).card) mj
  intro i mi
  by_cases e : i=j
  · subst i;omega
  exact Sharp.noSix123 (restrictPack h (erase_subset j I)) hx c (by omega) i (mem_erase.mpr ⟨e,mi⟩)
#print axioms small12
end Mark
