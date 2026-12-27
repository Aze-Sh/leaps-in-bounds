import Upper28
open Finset
open Z (Pack weight load)
open F5 (V Family Bucket Bins Present Listed)
open Fast (blocks)
open Pass28 (go stop)
namespace Shape29
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000
variable {X I : Finset V} {B : V → Finset V}


theorem seed (hx : X.card=11) {A D : Finset V} (sa : A.card=6)
    (sd : D.card=4) (ea : A⊆X) (ed : D⊆X) (sep : (D∩A).card=0) :
    ∃ f : Fin 11 → V,F5.Labels X f ∧ F5.rel f 63=A ∧ F5.rel f 960=D := by
  obtain ⟨a,ha⟩ := F5.startLabels sa
  obtain ⟨b,hb⟩ := F5.startLabels sd
  have dis : Disjoint D A := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp sep)
  obtain ⟨z,mz⟩ := card_pos.mp (show 0<(X \ (D∪A)).card by
    rw [card_sdiff_of_subset (union_subset ed ea),card_union_of_disjoint dis,sd,sa,hx];decide)
  have zz := mem_sdiff.mp mz
  let f : Fin 11 → V := fun i => if h : i.val<6 then a ⟨i.val,h⟩
    else if h' : i.val<10 then b ⟨i.val-6,by omega⟩ else z
  have ab (u w) : a u ≠ b w := by
    intro e
    exact disjoint_left.mp dis (hb.2 w) (e ▸ ha.2 u)
  have az (u) : a u ≠ z := fun e => zz.2 (mem_union.mpr (Or.inr (e ▸ ha.2 u)))
  have bz (u) : b u ≠ z := fun e => zz.2 (mem_union.mpr (Or.inl (e ▸ hb.2 u)))
  have inj : Function.Injective f := by
    intro i j e
    unfold f at e
    split_ifs at e
    · exact Fin.ext (congrArg (fun t : Fin 6 => t.val) (ha.1 e))
    · exact False.elim (ab _ _ e)
    · exact False.elim (az _ e)
    · exact False.elim (ab _ _ e.symm)
    · have q : i.val-6=j.val-6 := congrArg Fin.val (hb.1 e)
      exact Fin.ext (by omega)
    · exact False.elim (bz _ e)
    · exact False.elim (az _ e.symm)
    · exact False.elim (bz _ e.symm)
    exact Fin.ext (by omega)
  have hf : F5.Labels X f := by
    refine ⟨inj,?_⟩
    intro i
    unfold f;split_ifs
    · exact ea (ha.2 _)
    · exact ed (hb.2 _)
    exact zz.1
  refine ⟨f,hf,?_,?_⟩
  · apply eq_of_subset_of_card_le
    · intro t mt
      obtain ⟨i,mi,rfl⟩ := mem_image.mp mt
      have st : ∀ i : Fin 11, (63:ℕ).testBit i.val=true → i.val<6 := by decide +kernel
      have z := st i (mem_filter.mp mi).2
      rw [show f i=a ⟨i.val,z⟩ by simp [f,z]]
      exact ha.2 _
    rw [F5.rel,card_image_of_injective _ inj,F5.decSize,sa]
    decide
  apply eq_of_subset_of_card_le
  · intro t mt
    obtain ⟨i,mi,rfl⟩ := mem_image.mp mt
    have st : ∀ i : Fin 11, (960:ℕ).testBit i.val=true → 6 ≤ i.val ∧ i.val<10 := by decide +kernel
    obtain ⟨l,u⟩ := st i (mem_filter.mp mi).2
    rw [show f i=b ⟨i.val-6,by omega⟩ by simp [f,not_lt.mpr l,u]]
    exact hb.2 _
  rw [F5.rel,card_image_of_injective _ inj,F5.decSize,sd]
  decide

theorem startSix {F : Family} (hx : X.card=11) (sub : ∀ t∈F,t⊆X)
    {A D : Finset V} (ma : A∈F) (md : D∈F)
    (sa : A.card=6) (sd : D.card=4) (sep : (D∩A).card=0) :
    Present 11 X F [63,960] := by
  obtain ⟨f,hf,p,q⟩ := seed hx sa sd (sub _ ma) (sub _ md) sep
  refine ⟨f,hf,?_⟩
  intro i mi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mi
  rcases mi with rfl|rfl
  · rw [p];exact ma
  rw [q];exact md

#print axioms startSix
end Shape29
