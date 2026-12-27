import Closed329
open Finset
theorem contains_three_by_three_29_sharp
    (M : Fin 29 → Fin 29 → Bool)
    (many : 330 ≤ (univ.filter fun p : Fin 29 × Fin 29 => M p.1 p.2 = true).card) :
    ∃ R C : Finset (Fin 29), R.card = 3 ∧ C.card = 3 ∧
      ∀ i ∈ R, ∀ j ∈ C, M i j = true := by
  by_contra avoid
  apply zarankiewicz29_329
  refine ⟨M, ?_, ?_⟩
  · intro r c hr hc
    by_contra! all
    apply avoid
    refine ⟨univ.image r,univ.image c,?_,?_,?_⟩
    · rw [card_image_of_injective _ (show Function.Injective r from fun _ _ => hr _ _)];simp
    · rw [card_image_of_injective _ (show Function.Injective c from fun _ _ => hc _ _)];simp
    · intro a ma b mb
      obtain ⟨x,_,rfl⟩ := mem_image.mp ma
      obtain ⟨y,_,rfl⟩ := mem_image.mp mb
      simpa using all x y
  have e (i : Fin 29) : ((List.finRange 29).filter (M i)).length =
      (univ.filter (fun j => M i j = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 29).filter (M i))]
    congr 1
    ext
    simp
  simp_rw [e]
  rw [← List.sum_toFinset _ (List.nodup_finRange 29),
    show (List.finRange 29).toFinset = univ by ext; simp]
  simp only [card_filter,Fintype.sum_prod_type] at many ⊢
  exact many


#check contains_three_by_three_29_sharp
#print axioms contains_three_by_three_29_sharp
