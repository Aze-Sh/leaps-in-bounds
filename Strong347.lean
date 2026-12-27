import BetterCases
import Lower28
import Routes28
import EndT
import CompleteT
import FinishDrop
import MakeFirstEnd
import MakeNextEnd
import RouteA
import RouteB
import RouteC
import RouteD
open Finset
set_option maxHeartbeats 48000000
set_option maxRecDepth 95000

theorem Best.topTen : Best.Cover10 := by
  intro X I B h hx hi w
  exact G28.basis10 Pass28.allCases X I B h hx hi w (by intro a;omega)

theorem zarankiewicz30_347 : ¬ ZGoal 30 3 348 :=
  Twelve.finish Best.topTen Best.complete ⟨Fast.routeA,Fast.routeB,Fast.routeC,Fast.routeD⟩
    Best.twoOk Best.threeOk Rising.level6 Rising.level10 Rising.goFirst Rising.goNext Twelve.allT
#print axioms zarankiewicz30_347

theorem contains_three_by_three_30_strong
    (M : Fin 30 → Fin 30 → Bool)
    (many : 348 ≤ (univ.filter fun p : Fin 30 × Fin 30 => M p.1 p.2 = true).card) :
    ∃ R C : Finset (Fin 30), R.card = 3 ∧ C.card = 3 ∧
      ∀ i ∈ R, ∀ j ∈ C, M i j = true := by
  by_contra avoid
  apply zarankiewicz30_347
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
  have e (i : Fin 30) : ((List.finRange 30).filter (M i)).length =
      (univ.filter (fun j => M i j = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 30).filter (M i))]
    congr 1
    ext
    simp
  simp_rw [e]
  rw [← List.sum_toFinset _ (List.nodup_finRange 30),
    show (List.finRange 30).toFinset = univ by ext; simp]
  simp only [card_filter,Fintype.sum_prod_type] at many ⊢
  exact many

#print axioms zarankiewicz30_347
#check contains_three_by_three_30_strong
#print axioms contains_three_by_three_30_strong
