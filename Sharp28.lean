import Upper28
import Routes28
import GroupEven0
import GroupEven1
import GroupEven2
import GroupEven3
import GroupEven4
import GroupEven5
import GroupEven6
import GroupEven7
import GroupEven8
import GroupEven9
import GroupEven10
import GroupEven11
import GroupEven12
import GroupEven13
import GroupEven14
import GroupEven15
import GroupEven16
import GroupEven17
import GroupEven18
import GroupEven19
import GroupEven20
import GroupEven21
import GroupEven22
import GroupEven23
import GroupEven24
import GroupEven25
import GroupEven26
import GroupEven27
import GroupEven28
import GroupEven29
import GroupEven30
import GroupEven31
import GroupEven32
import GroupEven33
import GroupEven34
import GroupEven35
import GroupEven36
import GroupEven37
import GroupEven38
import GroupEven39
import GroupEven40
import GroupEven41
import GroupEven42
import GroupEven43
import GroupEven44
import GroupEven45
import GroupEven46
import GroupEven47
import GroupEven48
import GroupEven49
import GroupEven50
import GroupEven51
import GroupEven52
import GroupEven53
import GroupEven54
import GroupEven55
import GroupEven56
import GroupEven57
import GroupEven58
import GroupEven59
import GroupEven60
import GroupEven61
import GroupEven62
import GroupEven63
import GroupEven64
import GroupEven65
import GroupEven66
import GroupEven67
import GroupEven68
import GroupEven69
import GroupEven70
import GroupEven71
import GroupEven72
import GroupEven73
import GroupEven74
import GroupEven75
import GroupEven76
import GroupEven77
import GroupEven78
import GroupEven79
import GroupEven80
import GroupEven81
import GroupEven82
import GroupEven83
import GroupEven84
import GroupEven85
import GroupEven86
import GroupEven87
import GroupEven88
import GroupEven89
import GroupEven90
import GroupEven91
import GroupEven92
import GroupEven93
import GroupEven94
import GroupEven95
namespace G28
set_option maxHeartbeats 20000000
set_option maxRecDepth 36000
theorem cover10 : ∀ v ∈ G28.ten, Avoid 10 13 v := by
  intro v m
  simp only [G28.ten,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Even.end0
  · exact Even.end1
  · exact Even.end2
  · exact Even.end3
  · exact Even.end4
  · exact Even.end5
  · exact Even.end6
  · exact Even.end7
  · exact Even.end8
  · exact Even.end9
  · exact Even.end10
  · exact Even.end11
  · exact Even.end12
#print axioms cover10
theorem cover11 : ∀ v ∈ G28.eleven, Avoid 11 17 v := by
  intro v m
  simp only [G28.eleven,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Even.end13
  · exact Even.end14
  · exact Even.end15
  · exact Even.end16
  · exact Even.end17
  · exact Even.end18
  · exact Even.end19
  · exact Even.end20
  · exact Even.end21
  · exact Even.end22
  · exact Even.end23
  · exact Even.end24
  · exact Even.end25
  · exact Even.end26
  · exact Even.end27
  · exact Even.end28
  · exact Even.end29
  · exact Even.end30
  · exact Even.end31
  · exact Even.end32
  · exact Even.end33
  · exact Even.end34
  · exact Even.end35
  · exact Even.end36
  · exact Even.end37
  · exact Even.end38
  · exact Even.end39
  · exact Even.end40
  · exact Even.end41
  · exact Even.end42
  · exact Even.end43
  · exact Even.end44
  · exact Even.end45
  · exact Even.end46
  · exact Even.end47
  · exact Even.end48
  · exact Even.end49
  · exact Even.end50
  · exact Even.end51
  · exact Even.end52
  · exact Even.end53
  · exact Even.end54
  · exact Even.end55
  · exact Even.end56
  · exact Even.end57
  · exact Even.end58
  · exact Even.end59
  · exact Even.end60
  · exact Even.end61
  · exact Even.end62
  · exact Even.end63
  · exact Even.end64
  · exact Even.end65
  · exact Even.end66
  · exact Even.end67
  · exact Even.end68
  · exact Even.end69
  · exact Even.end70
  · exact Even.end71
  · exact Even.end72
  · exact Even.end73
  · exact Even.end74
  · exact Even.end75
  · exact Even.end76
  · exact Even.end77
  · exact Even.end78
  · exact Even.end79
#print axioms cover11
theorem cover12 : ∀ v ∈ G28.twelve, Avoid 12 19 v := by
  intro v m
  simp only [G28.twelve,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Even.end80
  · exact Even.end81
  · exact Even.end82
  · exact Even.end83
  · exact Even.end84
  · exact Even.end85
  · exact Even.end86
  · exact Even.end87
  · exact Even.end88
  · exact Even.end89
  · exact Even.end90
  · exact Even.end91
  · exact Even.end92
  · exact Even.end93
  · exact Even.end94
  · exact Even.end95
#print axioms cover12
theorem dataReady : Ready := ⟨⟨_,basis10 Pass28.allCases,cover10⟩,
    ⟨_,basis11 Pass28.allCases,cover11⟩,⟨_,basis12 Fast.routeC,cover12⟩⟩
#print axioms dataReady
end G28
open Finset
theorem zarankiewicz28_311 : ¬ ZGoal 28 3 312 := G28.finish G28.dataReady
#print axioms zarankiewicz28_311

theorem contains_three_by_three_28
    (M : Fin 28 → Fin 28 → Bool)
    (many : 312 ≤ (univ.filter fun p : Fin 28 × Fin 28 => M p.1 p.2 = true).card) :
    ∃ R C : Finset (Fin 28), R.card = 3 ∧ C.card = 3 ∧
      ∀ i ∈ R, ∀ j ∈ C, M i j = true := by
  by_contra avoid
  apply zarankiewicz28_311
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
  have e (i : Fin 28) : ((List.finRange 28).filter (M i)).length =
      (univ.filter (fun j => M i j = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 28).filter (M i))]
    congr 1
    ext
    simp
  simp_rw [e]
  rw [← List.sum_toFinset _ (List.nodup_finRange 28),
    show (List.finRange 28).toFinset = univ by ext; simp]
  simp only [card_filter,Fintype.sum_prod_type] at many ⊢
  exact many

#print axioms zarankiewicz28_311
#check contains_three_by_three_28
#print axioms contains_three_by_three_28
