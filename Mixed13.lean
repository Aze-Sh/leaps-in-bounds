import Cover13
open Finset F5
namespace K13
open Z (Pack weight)
open Fast
open Sharp (Linear frequency freq hist nineStar)
set_option maxHeartbeats 3800000
set_option maxRecDepth 7500
variable {X I L : Finset V} {B : V → Finset V}
theorem classify (h : Pack X I B) (hx : X.card=12) (six : ∀ i ∈ I,(B i).card≤6)
    (high : 4*I.card+12≤weight I B) :
    weight I B=4*I.card+12 ∧ ∃ m u, Present 12 X (I.image B) u ∧
      Seal m u ∧ (mainPart (I.image B)).card=m := by
  have x := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 4+(if (B j).card=5 then 1 else 0)+2*(if (B j).card=6 then 1 else 0))
    (by intro j mj;have := six j mj;split_ifs <;> omega)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← card_filter] at x
  let F := I.image B
  change weight I B ≤ I.card*4+freq I B 5+2*freq I B 6 at x
  rw [← frequency h (k:=5) (by decide),← frequency h (k:=6) (by decide)] at x
  change weight I B ≤ I.card*4+blocks F 5+2*blocks F 6 at x
  have d : Data X F := hist h hx
  have count : (mainPart F).card=blocks F 5+blocks F 6 := by
    unfold mainPart blocks
    rw [card_filter,card_filter,card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro u mu
    obtain ⟨i,mi,rfl⟩ := mem_image.mp mu
    have := six _ mi
    split_ifs <;> omega
  by_cases nz : blocks F 6=0
  · have cap : blocks F 5≤12 := by
      unfold F
      rw [frequency h (by decide : 3 ≤ 5)]
      exact (Z.fiveBound (Z.restrictPack h (filter_subset _ _)) hx.le
        (fun i mi => (mem_filter.mp mi).2)).trans hx.le
    obtain ⟨u,mu,rep⟩ := catalog12 d (by omega)
    exact ⟨by omega,12,u,rep,pure u mu,by change (mainPart F).card=12;omega⟩
  obtain ⟨u,mu⟩ := card_pos.mp (show 0 < (F.filter fun v => v.card=6).card from Nat.pos_of_ne_zero nz)
  obtain ⟨i,mi,rfl⟩ := mem_image.mp (mem_filter.mp mu).1
  have ms : B i ∈ F := mem_image_of_mem _ mi
  have size : (B i).card=6 := (mem_filter.mp mu).2
  obtain ⟨f,hf,e⟩ := labelA hx (h.sub _ mi) size
  have a : Listed 12 X F oneSix :=
    ⟨[4032],by simp [oneSix],f,hf,by simp [e];exact ms⟩
  have pos : 1 ≤ blocks F 6 := Nat.pos_of_ne_zero nz
  by_cases two : 2 ≤ blocks F 6
  · have t := go d a two stepduo
    exfalso
    by_cases three : 3 ≤ blocks F 6
    · have z := go d t three steptrio
      by_cases four : 4 ≤ blocks F 6
      · have u := go d z four stepquad
        by_cases five : 5 ≤ blocks F 6
        · exact stop (go d u five stepmaxFour)
        exact stop (go d u (by omega) stepquadLimit)
      exact stop (go d z (by omega) steptrioLimit)
    have o := go d t (by omega) steppairOne
    exact stop (go d o (by omega) steppairLimit)
  have b := nineStar d ms size (by omega)
  have q := go d b pos stepstarSix
  have r := go d q (by omega) stepwithNine
  have v := go d r (by omega) stepwithTen
  by_cases el : 11 ≤ blocks F 5
  · exact False.elim (stop (go d v el stepfewFive))
  obtain ⟨w,mw,rep⟩ := v
  exact ⟨by omega,11,w,rep,mixed w mw,by change (mainPart F).card=11;omega⟩

theorem mix (h : Pack X I B) (hx : X.card=12) (six : ∀ i ∈ I,(B i).card≤6)
    (sub : L ⊆ I) (big : ∀ i ∈ L,4≤(B i).card) (lin : Linear L B) :
    weight I B ≤ 4*I.card+12 ∧ (4*I.card+12 ≤ weight I B → L.card≤6) := by
  by_cases high : 4*I.card+12 ≤ weight I B
  · obtain ⟨w,m,u,rep,t,n⟩ := classify h hx six high
    exact ⟨w.le,fun _ => fromSeal h hx rep t n sub big lin⟩
  omega
#print axioms mix
end K13
