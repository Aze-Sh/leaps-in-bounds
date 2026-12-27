import Single119
import End123
import Move28
import List27
open Finset F5
open Z (Pack load weight sumLoads restrictPack loadTotal)
open Best (incid countImage)
namespace Uneven
set_option maxHeartbeats 3100000
set_option maxRecDepth 7200
variable {X I : Finset V} {B : V → Finset V}

theorem small (h : Pack X I B) (hx : X.card=12) (hi : I.card=27)
    (w : weight I B=119) (up : ∀ x ∈ X, load I B x≤10) (i) (mi : i ∈ I) :
    (B i).card≤5 := by
  have outside := sum_le_card_nsmul (X \ B i) (fun x => load I B x) 10
    (fun x mx => up x (mem_sdiff.mp mx).1)
  rw [smul_eq_mul,card_sdiff_of_subset (h.sub i mi),hx] at outside
  have t := sum_le_card_nsmul (I.erase i) (fun j => (B i ∩ B j).card) 2
    (fun j mj => h.meet i mi j (mem_erase.mp mj).2 (mem_erase.mp mj).1.symm)
  rw [smul_eq_mul,card_erase_of_mem mi,hi] at t
  have z := sum_sdiff (f:=load I B) (h.sub i mi)
  rw [loadTotal h.sub,w,sumLoads (B i) I B,← add_sum_erase I (fun j => (B i ∩ B j).card) mi,inter_self] at z
  have bp := card_le_card (h.sub i mi)
  omega

theorem description (h : Pack X I B) (hx : X.card=12) (hi : I.card=27)
    (w : weight I B=119) (up : ∀ x ∈ X, load I B x≤10) :
    (∀ i ∈ I, 3 ≤ (B i).card) ∧
      ((Fast.blocks (I.image B) 5=11 ∧ Fast.blocks (I.image B) 4=16) ∨
       (Fast.blocks (I.image B) 5=12 ∧ Fast.blocks (I.image B) 4=14 ∧
        ∃ i ∈ I, (B i).card=3)) := by
  have sm := small h hx hi w up
  let P := I.filter (fun i => (B i).card=5)
  have cp : P.card≤12 := (Z.fiveBound (restrictPack h (filter_subset _ _)) hx.le
    (fun i m => (mem_filter.mp m).2)).trans hx.le
  let lack (i) := 4-(B i).card
  have de := sum_congr (s₁:=I) (f:=fun i => (B i).card+lack i)
    (g:=fun i => 4+if (B i).card=5 then 1 else 0) rfl
    (by intro i mi;unfold lack;have := sm i mi;split <;> omega)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← card_filter,hi] at de
  change weight I B + (∑ i ∈ I, lack i) = 27*4 + P.card at de
  have lo (i) (mi : i ∈ I) : 3≤(B i).card := by
    have a := single_le_sum (f:=lack) (fun i _ => Nat.zero_le _) mi
    change 4-(B i).card ≤ _ at a
    omega
  have x := sum_congr (s₁:=I) (f:=fun i => (B i).card)
    (g:=fun i => 3+(if (B i).card=4 then 1 else 0)+2*(if (B i).card=5 then 1 else 0))
    rfl (by intro i m;have := lo i m;have := sm i m;split_ifs <;> omega)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,hi,← mul_sum,← card_filter,← card_filter] at x
  change weight I B=27*3 + Sharp.freq I B 4+2*P.card at x
  refine ⟨lo,?_⟩
  rw [Sharp.frequency h (by decide : 3≤5),Sharp.frequency h (by decide : 3≤4)]
  have a : Sharp.freq I B 5=P.card := rfl
  by_cases eq : P.card=11
  · left;omega
  right
  refine ⟨by omega,by omega,?_⟩
  by_contra! no
  have z : ∑ i ∈ I,lack i=0 := sum_eq_zero (by
    intro i mi;have := lo i mi;have := no i mi;unfold lack;omega)
  omega

structure Steps : Prop where
  prior : ∀ s ∈ stars12, Fast.Move 5 6 11 s Fast.eleven
  first : ∀ s ∈ Fast.eleven, Route s three
  prev : ∀ s ∈ base12, Pass28.Move 12 4 14 14 s G27.twelve
  extra : ∀ s ∈ G27.twelve, Extra s

theorem cases119 (steps : Steps) (h : Pack X I B) (hx : X.card=12) (hi : I.card=27)
    (w : weight I B=119)
    (lo : ∀ x ∈ X, 9 ≤ load I B x) (up : ∀ x ∈ X, load I B x≤10) :
    Listed 12 X (I.image B) three := by
  obtain ⟨size,p⟩ := description h hx hi w up
  have d := Sharp.hist h hx
  have inj : Set.InjOn B I := by
    intro i mi j mj e
    by_contra ne
    have a := h.meet i mi j mj ne
    rw [e,inter_self] at a
    have := size j mj;omega
  have hard : Marked X (I.image B) := by
    refine ⟨(card_image_of_injOn inj).trans hi,?_,?_⟩ <;>
      intro x mx <;> rw [countImage inj]
    · exact lo _ mx
    · exact up _ mx
  rcases p with ⟨p,q⟩|⟨p,q,j,mj,sj⟩
  · obtain ⟨s,ms,r⟩ := Fast.go d (Fast.star d p.ge) p.ge steps.prior
    exact steps.first _ ms _ _ d hard q r
  let v := B j
  have mv : v ∈ I.image B := mem_image_of_mem _ mj
  let G := (I.image B).erase v
  have g : Fast.Data X G := ⟨hx,fun _ m => d.sub _ (mem_erase.mp m).2,
    fun i mi k mk => d.ap _ (mem_erase.mp mi).2 _ (mem_erase.mp mk).2⟩
  have same (i : ℕ) (k : 4 ≤ i) : Fast.blocks G i=Fast.blocks (I.image B) i := by
    unfold Fast.blocks
    congr 1
    ext u
    simp only [mem_filter,G,mem_erase]
    exact ⟨fun a => ⟨a.1.2,a.2⟩,fun a => ⟨⟨by intro e;have t : v.card=3 := sj;have b:=a.2;rw [e] at b;omega,a.1⟩,a.2⟩⟩
  have z := Fast.catalog12 g ((same 5 (by decide)).trans p).ge
  have r : Pass28.Data 12 X G := ⟨g.size,g.sub,g.ap⟩
  obtain ⟨s,ms,a⟩ := Pass28.go r z ((same 4 (by decide)).trans q).ge steps.prev
  exact steps.extra _ ms _ _ d hard v mv sj a
#print axioms cases119
end Uneven
