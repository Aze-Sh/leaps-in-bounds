import Census30
open Finset Z R2
namespace G30
set_option maxHeartbeats 2600000
variable {A : M} {i : V} {g : V → F5.V}
theorem at11 (f : Free A) (m : total A=350) (k : d A i=11)
    (inj : Set.InjOn g ↑(row A i)) :
    Pack ((row A i).image g) (univ.erase i) (proj A (row A i) g) ∧
    ((row A i).image g).card=11 ∧ weight (univ.erase i) (proj A (row A i) g)=120 ∧
    (∀ x ∈ (row A i).image g, 10 ≤ load (univ.erase i) (proj A (row A i) g) x ∧
      load (univ.erase i) (proj A (row A i) g) x ≤ 12) := by
  have z := one f m i
  unfold bill money R2.b at z
  rw [k] at z
  refine ⟨projPack f (Subset.refl _) inj,(card_image_of_injOn inj).trans k,?_,?_⟩
  · rw [projWeight A i inj,occCost]
    omega
  intro x mx
  obtain ⟨j,mj,rfl⟩ := mem_image.mp mx
  have lo := min11 (trFree f) ((trTotal A).trans m) j
  have hi := max13 (trFree f) ((trTotal A).trans m) j
  have e := colLoad (A:=A) (i:=i) (Subset.refl _) inj mj
  omega

theorem regular11 (f : Free A) (m : total A=350) (k : d A i=11) (j) (ne : j≠i) :
    4 ≤ (row A j ∩ row A i).card ∧ (row A j ∩ row A i).card ≤ 5 := by
  obtain ⟨g,inj⟩ := chooseTag (show (row A i).card ≤ 29 from k.le.trans (by decide))
  obtain ⟨q,u,t,l⟩ := at11 f m k inj
  have v := all45 q u (by simp) t l j (mem_erase.mpr ⟨ne,mem_univ _⟩)
  unfold proj at v
  rw [card_image_of_injOn (inj.mono inter_subset_left),inter_comm] at v
  exact v

theorem noDegree11 (f : Free A) (m : total A=350) (i : V) : d A i ≠ 11 := by
  intro k
  have ft := trFree f
  have mt := (trTotal A).trans m
  obtain ⟨g,inj⟩ := chooseTag (show (row A i).card ≤ 29 from k.le.trans (by decide))
  obtain ⟨q,u,t,l⟩ := at11 f m k inj
  have link : ∀ x ∈ (row A i).image g, load (univ.erase i) (proj A (row A i) g) x=10 →
      ∀ y ∈ (row A i).image g, y ≠ x →
      3 ≤ pairLoad (univ.erase i) (proj A (row A i) g) x y := by
    intro x mx dx y my ne
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mx
    obtain ⟨r,mr,rfl⟩ := mem_image.mp my
    have e := colLoad (A:=A) (i:=i) (Subset.refl _) inj mj
    rw [dx] at e
    have c := (regular11 ft mt e.symm r (fun z => ne (congrArg g z))).1
    rw [← colPair (A:=A) (i:=i) (Subset.refl _) inj mj mr] at c
    omega
  have cat := finishCatalog q u (by simp) t l link
  have ok : GoodExterior A i (row A i) :=
    ⟨rfl,max13 ft mt,fun j eq b ne => regular11 ft mt eq b ne.symm⟩
  have v := ext120 f inj k ok cat
  have a := splitMass A i (row A i)
  have w := projWeight A i inj
  rw [t] at w
  rw [m,k,← w,show (row A i).card=11 from k] at a
  omega

theorem no350 : ¬ ZGoal 30 3 350 := by
  intro high
  obtain ⟨A,f,m⟩ := exactWeight 30 350 high
  have u := sum_le_sum (s:=univ) (f:=fun _ => 12) (g:=d A)
    (by intro i _;have := min11 f m i;have := noDegree11 f m i;omega)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at u
  change 30*12 ≤ total A at u
  rw [m] at u;omega
end G30

/-- The order-30 Zarankiewicz upper bound. -/
theorem contains_three_by_three_30
    (M : Fin 30 → Fin 30 → Bool)
    (many : 350 ≤ (univ.filter fun p : Fin 30 × Fin 30 => M p.1 p.2 = true).card) :
    ∃ R C : Finset (Fin 30), R.card = 3 ∧ C.card = 3 ∧
      ∀ i ∈ R, ∀ j ∈ C, M i j = true := by
  by_contra avoid
  apply G30.no350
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

#print axioms G30.no350
#check contains_three_by_three_30
#print axioms contains_three_by_three_30
