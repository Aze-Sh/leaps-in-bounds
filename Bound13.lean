import Choose13
open Finset F5
namespace K13
open Z (Pack weight load)
set_option maxHeartbeats 2400000
variable {X : Finset V}

theorem largeBlocks {I : Finset V} {B : V → Finset V}
    (h : Pack X I B) (hx : X.card=13) (large : ∀ i ∈ I, 5 ≤ (B i).card) :
    weight I B ≤ 4*I.card+18 := by
  by_cases big : ∃ i ∈ I,8 ≤ (B i).card
  · obtain ⟨i,mi,b⟩ := big
    have := huge h hx mi b
    omega
  have sm (i) (mi : i ∈ I) : (B i).card≤7 := by
    by_contra! gt
    exact big ⟨i,mi,gt⟩
  by_cases six : ∃ i ∈ I,6 ≤ (B i).card
  · obtain ⟨x,mx,⟨i,mi,xi,si⟩,cap⟩ := point h hx sm six
    rcases withoutPoint h hx large mx cap with p|⟨_,q⟩
    · exact p
    have := q i mi xi
    omega
  have five (i) (mi : i ∈ I) : (B i).card=5 := by
    have a := large i mi
    have v : ¬6≤(B i).card := fun w => six ⟨i,mi,w⟩
    omega
  obtain ⟨x,mx,lo⟩ := exists_min_image X (load I B) (card_pos.mp (by omega))
  have cap (j) (mj : j ∈ I) : ((B j).erase x).card≤6 :=
    card_erase_le.trans ((five _ mj).le.trans (by decide))
  rcases withoutPoint h hx large mx cap with p|⟨l,_⟩
  · exact p
  have t := sum_le_sum lo
  rw [sum_const,smul_eq_mul,hx,Z.loadTotal h.sub] at t
  have w : weight I B=I.card*5 := by
    unfold weight
    rw [sum_congr rfl five,sum_const,smul_eq_mul]
  have q := mix (Z.packDelete h x) (by rw [card_erase_of_mem mx,hx]) cap
    (empty_subset _) (by simp) (by simp [Sharp.Linear])
  have v := Z.weightErase x I B
  omega

variable {ι : Type} [DecidableEq ι] {I : Finset ι} {B : ι → Finset V}
theorem reindexed (h : Pack X I B) (hx : X.card=13)
    (large : ∀ i ∈ I, 5 ≤ (B i).card) (small : I.card≤29) :
    weight I B ≤ 4*I.card+18 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card V by simpa [V] using small)
  let J : Finset V := univ.image e
  let D : V → Finset V := Function.extend e (fun i => B i.val) (fun _ => ∅)
  have eg (i : I) : D (e i)=B i.val := e.injective.extend_apply _ _ i
  have c : J.card=I.card := by
    rw [show J=univ.image e from rfl,card_image_of_injective _ e.injective,card_univ,Fintype.card_coe]
  have m : Pack X J D := by
    constructor
    · intro i mi
      obtain ⟨j,_,rfl⟩ := mem_image.mp mi
      rw [eg]
      exact h.sub j.val j.property
    intro i mi j mj ne
    obtain ⟨u,_,rfl⟩ := mem_image.mp mi
    obtain ⟨v,_,rfl⟩ := mem_image.mp mj
    rw [eg,eg]
    exact h.meet _ u.property _ v.property (fun t => ne (congrArg e (Subtype.ext t)))
  have eq : weight J D=weight I B := by
    unfold weight J
    rw [sum_image e.injective.injOn]
    simp_rw [eg]
    exact sum_coe_sort I (fun i => (B i).card)
  rw [← eq,← c]
  apply largeBlocks m hx
  intro i mi
  obtain ⟨j,_,rfl⟩ := mem_image.mp mi
  rw [eg]
  exact large _ j.property

theorem general (h : Pack X I B) (hx : X.card=13) : weight I B ≤ 4*I.card+18 := by
  let H := I.filter (fun i => 5 ≤ (B i).card)
  have hs : H ⊆ I := filter_subset _ _
  have big (i) (mi : i ∈ H) : 5≤(B i).card := (mem_filter.mp mi).2
  have small : H.card≤18 := by
    by_contra! too
    obtain ⟨S,sub,sc⟩ := exists_subset_card_eq (show 19 ≤ H.card by omega)
    have v := reindexed (Z.restrictPack h (sub.trans hs)) hx (fun i mi => big i (sub mi)) (by omega)
    have q := sum_le_sum (s:=S) (f:=fun _ => 5) (g:=fun i => (B i).card)
      (fun i mi => big i (sub mi))
    rw [sum_const,smul_eq_mul,sc] at q
    change 19*5≤weight S B at q
    omega
  have cap := reindexed (Z.restrictPack h hs) hx big (by omega)
  have z := sum_le_card_nsmul (I \ H) (fun i => (B i).card) 4 (by
    intro i mi
    obtain ⟨l,n⟩ := mem_sdiff.mp mi
    by_contra! gt
    exact n (mem_filter.mpr ⟨l,gt⟩))
  rw [smul_eq_mul,card_sdiff_of_subset hs] at z
  have eq := sum_sdiff (f:=fun i => (B i).card) hs
  unfold weight at cap ⊢
  have := card_le_card hs
  omega
#print axioms general
end K13
