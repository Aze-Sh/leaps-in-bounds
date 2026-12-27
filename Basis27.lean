import Mixed11
open Finset Z R2
namespace G27
open Pass28 (Cases Move Data go stop)
open F5 (Family Listed Present)
open Fast (blocks)
open Sharp (frequency freq hist)
set_option maxHeartbeats 3700000
set_option maxRecDepth 26000
variable {X I : Finset V} {B : V → Finset V}
theorem prep {n} (h : Pack X I B) (k : X.card=n) : Data n X (I.image B) := by
  refine ⟨k,?_,?_⟩
  · intro a ma
    obtain ⟨i,mi,rfl⟩ := mem_image.mp ma
    exact h.sub _ mi
  intro x mx y my ne
  obtain ⟨i,mi,rfl⟩ := mem_image.mp mx
  obtain ⟨j,mj,rfl⟩ := mem_image.mp my
  exact h.meet _ mi _ mj (fun e => ne (congrArg B e))

theorem basis10 (c : Rated.Paths) (h : Pack X I B) (hx : X.card=10) (hi : I.card=26) (w : weight I B=104) :
    Listed 10 X (I.image B) G27.ten := by
  have sm := Sharp.tenEqEven h hx (by omega) (by omega)
  have full (i) (mi : i ∈ I) : (B i).card=4 := by
    by_contra ne
    have t := sum_lt_sum sm ⟨i,mi,lt_of_le_of_ne (sm i mi) ne⟩
    rw [sum_const,smul_eq_mul,hi] at t
    change weight I B < 26*4 at t
    omega
  have f4 : 26 ≤ blocks (I.image B) 4 := by
    rw [frequency h (by decide),freq,filter_true_of_mem full,hi]
  have d := prep h hx
  obtain ⟨x,mx,t⟩ : ∃ x ∈ X, 11 ≤ load I B x := by
    by_contra! no
    have z := sum_le_card_nsmul X (load I B) 10 (by intro y my;have := no y my;omega)
    rw [loadTotal h.sub,hx,w,smul_eq_mul] at z
    omega
  let J := I.filter (x ∈ B ·)
  have js : J ⊆ I := filter_subset _ _
  have inj : Set.InjOn B ↑J := by
    intro i mi j mj e
    by_contra ne
    have a := h.meet i (js mi) j (js mj) ne
    rw [← e,inter_self,full i (js mi)] at a
    omega
  let L := J.image B
  have sub : L ⊆ I.image B := image_mono B js
  have fix : F5.fixed 10 4 X L := by
    refine ⟨hx,fun _ m _ n => d.ap _ (sub m) _ (sub n),?_⟩
    intro v mv
    obtain ⟨i,mi,rfl⟩ := mem_image.mp mv
    exact ⟨h.sub _ (js mi),full i (js mi)⟩
  have large : 11 ≤ L.card := by unfold L;rw [card_image_of_injOn inj];exact t
  have star : ∃ y ∈ X, ∀ v ∈ L, y ∈ v := by
    refine ⟨x,mx,?_⟩
    intro u mu
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mu
    exact (mem_filter.mp mj).2
  obtain ⟨f,hf⟩ := F5.startLabels hx
  have r := Anchor.start X L fix large star ⟨f,hf,by simp⟩
  exact go d (F5.listedMono r sub) f4 c.haveTen


theorem basis11 (c : Rated.Paths) (u : Cases) (h : Pack X I B)
    (hx : X.card=11) (hi : I.card=26)
    (w : weight I B=109 ∨ weight I B=110) :
    (weight I B=109 ∧ Listed 11 X (I.image B) G27.eleven) ∨
    (weight I B=110 ∧ Listed 11 X (I.image B) G27.full) := by
  have d := prep h hx
  have f3 := frequency h (k:=3) (by decide)
  have f4 := frequency h (k:=4) (by decide)
  have f5 := frequency h (k:=5) (by decide)
  by_cases sm : ∀ j ∈ I, (B j).card≤5
  case neg =>
    push Not at sm
    obtain ⟨j,mj,bad⟩ := sm
    obtain ⟨ww,r,t,q⟩ := six11 h hx hi (by omega) j mj bad
    change freq I B 4=22 at t
    change freq I B 5=3 at q
    have a := go d r (by omega) c.haveStar1
    have b := go d a (by omega) c.haveStar2
    have z := go d b (by omega) c.haveStar3
    exact Or.inl ⟨ww,go d z (by omega) c.haveFinalStar⟩
  have p : freq I B 5 ≤ 11 :=
    (fiveBound (restrictPack h (filter_subset _ _)) (by omega) (fun i m => (mem_filter.mp m).2)).trans hx.le
  have q := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 4+(if (B j).card=5 then 1 else 0)) (by
     intro j mj;have := sm j mj;split <;> omega)
  have v := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 3+(if (B j).card=4 then 1 else 0)+2*(if (B j).card=5 then 1 else 0))
    (by intro j mj;have := sm j mj;split_ifs <;> omega)
  have x := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 2+(if (B j).card=3 then 1 else 0)+2*(if (B j).card=4 then 1 else 0)+
      3*(if (B j).card=5 then 1 else 0)) (by intro j mj;have := sm j mj;split_ifs <;> omega)
  have y := sum_le_sum (s:=I) (g:=fun j => (B j).card)
    (f:=fun j => 4*(if (B j).card=4 then 1 else 0)+5*(if (B j).card=5 then 1 else 0))
    (by intro j mj;split_ifs <;> omega)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hi,← card_filter] at q v x y
  change weight I B ≤ 26*4+freq I B 5 at q
  change weight I B ≤ 26*3+freq I B 4+2*freq I B 5 at v
  change weight I B ≤ 26*2+freq I B 3+2*freq I B 4+3*freq I B 5 at x
  change 4*freq I B 4+5*freq I B 5 ≤ weight I B at y
  obtain ⟨sy,inc,ep,_⟩ := F5.extracted h hx
  have pb : 5 ≤ (F5.binsOf I B 5).card := by
    rw [ep]
    exact (show 5 ≤ freq I B 5 by omega)
  have a := F5.classify11 ⟨sy.p,pb,by simp⟩
  have old := F5.listedMono a (Subset.trans subset_union_left inc)
  by_cases p6 : 6 ≤ blocks (I.image B) 5
  case neg => exact Or.inl ⟨by omega,go d old (by omega) c.haveFive⟩
  have l6 := go d old p6 u.jobNext5
  by_cases p7 : 7 ≤ blocks (I.image B) 5
  case neg =>
    rcases w with w|w
    · have B6 := go d l6 (by omega) c.haveSix
      exact Or.inl ⟨w,go d B6 (by omega) c.haveThree⟩
    exact Or.inr ⟨w,go d l6 (by omega) c.haveFull⟩
  have l7 := go d l6 p7 u.jobNext6
  by_cases p8 : 8 ≤ blocks (I.image B) 5
  case neg =>
    by_cases by8 : 18 ≤ blocks (I.image B) 4
    · exact False.elim (stop (go d l7 by8 u.jobBan7))
    have B7 := go d l7 (by omega) c.haveSeven
    exact Or.inl ⟨by omega,go d B7 (by omega) c.haveTwo⟩
  exfalso
  have l8 := go d l7 p8 u.jobNext7
  by_cases p9 : 9 ≤ blocks (I.image B) 5
  case neg => exact stop (go d l8 (by omega) c.haveBan8)
  have l9 := go d l8 p9 u.jobNext8
  by_cases p10 : 10 ≤ blocks (I.image B) 5
  case neg => exact stop (go d l9 (by omega) c.haveBan9)
  have l10 := go d l9 p10 u.jobNext9
  by_cases p11 : 11 ≤ blocks (I.image B) 5
  case neg => exact stop (go d l10 (by omega) c.haveBan10)
  have l11 := go d l10 p11 u.jobNext10
  exact stop (go d l11 (by omega) c.haveBan11)
#print axioms basis10
#print axioms basis11
end G27
