import Simples
open Finset Z R2
namespace Span
set_option maxHeartbeats 2600000

theorem resize {X : Finset F5.V} {I : Finset V} {B : V → Finset F5.V}
    (h : Pack X I B) (hi : I.card=28) :
    ∃ (J : Finset F5.V) (C : F5.V → Finset F5.V), Pack X J C ∧ J.card=28 ∧
      weight J C=weight I B ∧ J.image C=I.image B ∧ ∀ x, load J C x=load I B x := by
  obtain ⟨e,inj⟩ := G30.chooseTag (show I.card ≤ 29 by omega)
  let J := I.image e
  have t (j) (mj : j ∈ J) : ∃ a ∈ I, e a=j := mem_image.mp mj
  choose! back hs ee using t
  let C i := B (back i)
  have eq (i) (mi : i ∈ I) : C (e i)=B i := by
    have ej := mem_image_of_mem e mi
    exact congrArg B (inj (hs _ ej) mi (ee _ ej))
  refine ⟨J,C,⟨fun j mj => h.sub _ (hs _ mj),?_⟩,(card_image_of_injOn inj).trans hi,?_,?_,?_⟩
  · intro j mj k mk ne
    apply h.meet _ (hs _ mj) _ (hs _ mk)
    intro a;exact ne ((ee _ mj).symm.trans ((congrArg e a).trans (ee _ mk)))
  · unfold weight J
    rw [sum_image inj]
    exact sum_congr rfl (fun i mi => congrArg card (eq i mi))
  · unfold J
    rw [image_image]
    exact image_congr (fun i mi => eq i mi)
  intro x
  unfold load J
  rw [card_filter,card_filter,sum_image inj]
  exact sum_congr rfl (by intro i mi;rw [eq _ mi])

theorem tag {A : Mat30} {i : V} {g : V → F5.V} (f : Free A) (a : Blank A) (ne : i≠dummy)
    (inj : Set.InjOn g ↑(row A i)) :
    ∃ (J : Finset F5.V) (C : F5.V → Finset F5.V),
    Pack ((row A i).image g) J C ∧ J.card=28 ∧ weight J C=cost A i ∧
    J.image C=project A i (row A i) g ∧
    ∀ x ∈ row A i, load J C (g x)+1=d (tr A) x := by
  let B := G30.proj A (row A i) g
  have h : Pack ((row A i).image g) (univ.erase i) B := G30.projPack f (Subset.refl _) inj
  have m : dummy ∈ univ.erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have z : B dummy=∅ := by simp [B,G30.proj,show row A dummy=∅ from a]
  obtain ⟨J,C,p,c,w,s,l⟩ := resize (restrictPack h (erase_subset _ _)) (nrows ne)
  refine ⟨J,C,p,c,?_,s,?_⟩
  · have e : weight (univ.erase i) B=cost A i :=
      (G30.projWeight A i inj).trans (occCost _ _)
    rw [w,← e]
    unfold weight
    rw [← add_sum_erase (univ.erase i) (fun j => (B j).card) m,z,card_empty,Nat.zero_add]
  intro x mx
  have q : load (univ.erase i) B (g x)+1=d (tr A) x :=
    G30.colLoad (A:=A) (i:=i) (Subset.refl _) inj mx
  rw [l,← q,load,load,filter_erase,
     erase_eq_of_notMem (by simp [z])]

theorem large {A : Mat30} {i : V} (f : Free A) (a : Blank A) (ne : i≠dummy)
    (k : 13≤d A i) : cost A i ≤ 10*d A i+1 := by
  let I := source i
  let B j := row A i ∩ row A j
  have p : Pack (row A i) I B := restrictPack (packRow A f i) (erase_subset _ _)
  have w : weight I B=cost A i := by
    have m : dummy ∈ univ.erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
    change weight I B=weight (univ.erase i) B
    have h := add_sum_erase (univ.erase i) (fun j => (B j).card) m
    rw [show B dummy=∅ by simp [B,show row A dummy=∅ from a],card_empty,Nat.zero_add] at h
    exact h
  have cap := grow p (u:=131) k (by
    intro X F h xl
    obtain ⟨g,inj⟩ := G30.chooseTag (show X.card≤29 by omega)
    let D j := (F j).image g
    have q : Pack (X.image g) I D := by
      refine ⟨fun j mj => image_subset_image (h.sub _ mj),?_⟩
      intro j mj l ml se
      unfold D
      rw [← image_inter_of_injOn _ _ (inj.mono (Set.union_subset (show (↑(F j) : Set V) ⊆ ↑X from h.sub j mj) (h.sub l ml)))]
      exact card_image_le.trans (h.meet _ mj _ ml se)
    have e : weight I D=weight I F :=
      sum_congr rfl (fun j mj => card_image_of_injOn (inj.mono (h.sub j mj)))
    obtain ⟨J,C,pk,jc,v,_⟩ := resize q (nrows ne)
    rw [← e,← v]
    exact Sharp.cap13 pk ((card_image_of_injOn inj).trans xl) jc)
  rw [w] at cap
  change cost A i≤131+(d A i-13)*(131/13) at cap
  omega
#print axioms large
end Span
