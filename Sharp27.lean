import AllPaths27
import Routes28
import Certifiedten
import Certifiedfull
import Certifiedtwelve
import Certifiedeleven
open Finset
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000
theorem zarankiewicz27_293 : ¬ ZGoal 27 3 294 :=
  G27.finish Rated.complete Pass28.allCases
    ⟨G27.entriesten,G27.entriesfull,G27.entrieseleven,G27.entriestwelve⟩
#print axioms zarankiewicz27_293

theorem contains_three_by_three_27
    (M : Fin 27 → Fin 27 → Bool)
    (many : 294 ≤ (univ.filter fun p : Fin 27 × Fin 27 => M p.1 p.2 = true).card) :
    ∃ R C : Finset (Fin 27), R.card = 3 ∧ C.card = 3 ∧
      ∀ i ∈ R, ∀ j ∈ C, M i j = true := by
  by_contra avoid
  apply zarankiewicz27_293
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
  have e (i : Fin 27) : ((List.finRange 27).filter (M i)).length =
      (univ.filter (fun j => M i j = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 27).filter (M i))]
    congr 1
    ext
    simp
  simp_rw [e]
  rw [← List.sum_toFinset _ (List.nodup_finRange 27),
    show (List.finRange 27).toFinset = univ by ext; simp]
  simp only [card_filter,Fintype.sum_prod_type] at many ⊢
  exact many

#print axioms zarankiewicz27_293
#check contains_three_by_three_27
#print axioms contains_three_by_three_27
