import Small30
import Derived30
open Finset Z R2
namespace G30
set_option maxHeartbeats 2000000
variable {X : Finset F5.V} {I : Finset Pt} {B : Pt → Finset F5.V}

theorem exceed (v : F5.Present 11 X (I.image B) F5.h0) :
    ∃ x ∈ X, 13 ≤ load I B x := by
  obtain ⟨f,hf,g⟩ := v
  let L := F5.h0.filter (fun b => b.testBit 10)
  have len : L.length=13 := by decide +kernel
  have distinct : F5.FiniteList 11 L := by decide +kernel
  let x := f ⟨10,by decide⟩
  have sub : (L.map (F5.rel f)).toFinset ⊆ (I.filter (x ∈ B ·)).image B := by
    intro U mU
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mU)
    obtain ⟨m,h⟩ := List.mem_filter.mp my
    obtain ⟨i,mi,e⟩ := mem_image.mp (g y m)
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mi,?_⟩,e⟩
    rw [e]
    exact mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,h⟩)
  have a := (card_le_card sub).trans card_image_le
  rw [F5.howMany hf distinct,len] at a
  exact ⟨_,hf.2 _,a⟩

theorem all45 (h : Pack X I B) (k : X.card=11) (c : I.card=29)
    (w : weight I B=120) (l : ∀ x ∈ X, 10 ≤ load I B x ∧ load I B x ≤ 12) :
    ∀ j ∈ I, 4 ≤ (B j).card ∧ (B j).card ≤ 5 := by
  have sm := smallOn11 h k c w (fun x mx => (l _ mx).1)
  intro j mj
  refine ⟨?_,sm _ mj⟩
  by_contra! low
  let J := I.erase j
  have js : J ⊆ I := erase_subset _ _
  have ec : J.card=28 := by unfold J;rw [card_erase_of_mem mj,c]
  have hw : (B j).card + weight J B = 120 := (add_sum_erase _ _ mj).trans w
  have pk := restrictPack h js
  have bound := eleven node0_0 pk k (by omega) (fun i mi => sm _ (js mi))
  have eq : weight J B=117 := by omega
  obtain ⟨p,q,norm⟩ := topEleven node0_0 pk k ec eq
  obtain ⟨sy,inc,ep,eq'⟩ := extracted pk k
  have cov (x) (mx : x ∈ X) : ∃ z ∈ binsOf J B 4, x ∈ z := by
    have lx := (l x mx).1
    have u : 9 ≤ (J.filter (x ∈ B ·)).card := by
      unfold load at lx
      unfold J
      rw [filter_erase]
      by_cases hit : j ∈ I.filter (x ∈ B ·)
      · rw [card_erase_of_mem hit];omega
      rw [erase_eq_of_notMem hit];omega
    obtain ⟨i,mi,ne⟩ := exists_mem_notMem_of_card_lt_card (show
      (J.filter fun i => (B i).card=5).card < (J.filter (x ∈ B ·)).card by omega)
    obtain ⟨v,m⟩ := mem_filter.mp mi
    have sz : (B i).card=4 := by
      have := norm i v
      by_contra z
      exact ne (mem_filter.mpr ⟨v,by omega⟩)
    exact ⟨B i,mem_image_of_mem _ (mem_filter.mpr ⟨v,sz⟩),m⟩
  have hit := F5.done11 _ _ _ sy (ep.trans p) (eq'.trans q) cov
  obtain ⟨x,mx,r⟩ := exceed (B:=B) (I:=I) (F5.presentMono hit (inc.trans (image_mono B js)))
  exact (l _ mx).2.not_gt r

theorem finishCatalog (h : Pack X I B) (k : X.card=11) (c : I.card=29)
    (w : weight I B=120) (l : ∀ x ∈ X, 10 ≤ load I B x ∧ load I B x ≤ 12)
    (r : ∀ x ∈ X, load I B x=10 → ∀ y ∈ X, y ≠ x → 3 ≤ pairLoad I B x y) :
    F5.Listed 11 X (I.image B) LP30.cat := by
  have sz := all45 h k c w l
  obtain ⟨sy,inc,ep,eq⟩ := extracted h k
  have a := sum_congr (s₁:=I) rfl (f:=fun j => (B j).card)
    (g:=fun j => 4+if (B j).card=5 then 1 else 0) (by
      intro j mj;have := sz _ mj;split <;> omega)
  have e := sum_congr (s₁:=I) rfl (f:=fun j => (B j).card+(if (B j).card=4 then 1 else 0))
    (g:=fun _ => 5) (by
      intro j mj;have := sz _ mj;split <;> omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter,c] at a e
  unfold weight at w
  rw [w] at a e
  have u : (I.filter fun i => (B i).card=5).card=4 := by omega
  have v : (I.filter fun i => (B i).card=4).card=25 := by omega
  exact F5.listedMono (LP30.derived sy (ep.trans u) (eq.trans v) (systemShape h k c sz l r)) inc
#print axioms finishCatalog
end G30
