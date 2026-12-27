import Strict348
import PairLimit
open Finset Z R2
namespace Best
open Mark (P)
set_option maxHeartbeats 500000

theorem reindex {X : Finset Mark.V} {I : Finset P} {B : P → Finset Mark.V}
    (h : Pack X I B) (hi : I.card=29) :
    ∃ D : Mark.V → Finset Mark.V, Pack X univ D ∧ weight univ D = weight I B ∧
      univ.image D = I.image B ∧ (∀ x, load univ D x = load I B x) ∧
      ∀ x y, (univ.filter (fun i => x ∈ D i ∧ y ∈ D i)).card =
        (I.filter fun i => x ∈ B i ∧ y ∈ B i).card := by
  let e : Mark.V ≃ I := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hi])).symm
  let D (i : Mark.V) := B (e i).val
  have sum (f : P → ℕ) : ∑ i, f (e i).val = ∑ i ∈ I,f i := by
    exact (e.sum_comp (fun a => f a.val)).trans (sum_coe_sort I f)
  refine ⟨D,⟨?_,?_⟩,sum (fun i => (B i).card),?_,?_,?_⟩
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
  · intro x
    unfold load
    rw [card_filter,card_filter]
    exact sum (fun i => if x ∈ B i then 1 else 0)
  intro x y
  rw [card_filter,card_filter]
  exact sum (fun i => if x ∈ B i ∧ y ∈ B i then 1 else 0)

#print axioms reindex
end Best
