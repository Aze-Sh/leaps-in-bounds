import ShapeAPI119
import Lower28
import RouteA
import RulesTwelveEnd
import MixedFinish
open Finset F5
namespace Mark28
open Z (Pack weight)
open Fast
set_option maxHeartbeats 850000
set_option maxRecDepth 24000
variable {X I : Finset F5.V} {B : F5.V → Finset F5.V} {K : Bins}

/-- The large-block inequality already gives a strict improvement over
119 when a block contains at least seven of the twelve positions. -/
theorem size119 (h : Pack X I B) (hx : X.card=12) (hi : I.card=27)
    (w : weight I B=119) (i) (mi : i∈I) : (B i).card≤6 := by
  by_contra! big
  have lim := Z.heavy h hx.le (by omega) mi (by omega) (by omega)
  have sm := (card_le_card (h.sub i mi)).trans hx.le
  rw [hx,hi,w] at lim
  generalize (B i).card=k at lim big sm
  interval_cases k <;> norm_num [Nat.choose] at lim

/-- Multiplicity is retained at sizes zero, one and two. The frequencies
of larger blocks agree with those in the image by the packing property. -/
theorem profile119 (h : Pack X I B) (hx : X.card=12) (hi : I.card=27)
    (w : weight I B=119) :
    let F := I.image B
    11≤blocks F 5+2*blocks F 6 ∧
    38≤blocks F 4+2*blocks F 5+3*blocks F 6 ∧
    65≤blocks F 3+2*blocks F 4+3*blocks F 5+4*blocks F 6 ∧
    4*blocks F 4+5*blocks F 5+6*blocks F 6≤119 := by
  have sm := size119 h hx hi w
  have x := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 4+(if (B j).card=5 then 1 else 0)+2*(if (B j).card=6 then 1 else 0))
    (by intro j mj;have := sm j mj;split_ifs <;> omega)
  have y := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 3+(if (B j).card=4 then 1 else 0)+2*(if (B j).card=5 then 1 else 0)+
      3*(if (B j).card=6 then 1 else 0)) (by intro j mj;have := sm j mj;split_ifs <;> omega)
  have z := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 2+(if (B j).card=3 then 1 else 0)+2*(if (B j).card=4 then 1 else 0)+
      3*(if (B j).card=5 then 1 else 0)+4*(if (B j).card=6 then 1 else 0))
    (by intro j mj;have := sm j mj;split_ifs <;> omega)
  have t := sum_le_sum (s:=I)
    (f:=fun j => 4*(if (B j).card=4 then 1 else 0)+5*(if (B j).card=5 then 1 else 0)+
      6*(if (B j).card=6 then 1 else 0)) (g:=fun j => (B j).card)
    (by intro j mj;split_ifs <;> omega)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,hi,←card_filter] at x y z t
  dsimp only
  rw [Sharp.frequency h (by decide : 3≤5), Sharp.frequency h (by decide : 3≤6),
      Sharp.frequency h (by decide : 3≤4), Sharp.frequency h (by decide : 3≤3)]
  change weight I B ≤ 27*4+Sharp.freq I B 5+2*Sharp.freq I B 6 at x
  change weight I B ≤ 27*3+Sharp.freq I B 4+2*Sharp.freq I B 5+3*Sharp.freq I B 6 at y
  change weight I B ≤ 27*2+Sharp.freq I B 3+2*Sharp.freq I B 4+
    3*Sharp.freq I B 5+4*Sharp.freq I B 6 at z
  change 4*Sharp.freq I B 4+5*Sharp.freq I B 5+6*Sharp.freq I B 6≤weight I B at t
  omega

/-- The four numerical extension obligations suffice for the full
indexed-packing chart, with no restrictions on point loads. -/
theorem coverage (K : F5.Bins) (a : ShapeSteps K) : G28.Chart 12 119 K := by
  intro X I B h hx hi w _
  let F := I.image B
  have d : Fast.Data X F := Sharp.hist h hx
  obtain ⟨p,q,t,s⟩ := profile119 h hx hi w
  change 11≤blocks F 5+2*blocks F 6 at p
  change 38≤blocks F 4+2*blocks F 5+3*blocks F 6 at q
  change 65≤blocks F 3+2*blocks F 4+3*blocks F 5+4*blocks F 6 at t
  change 4*blocks F 4+5*blocks F 5+6*blocks F 6≤119 at s
  by_cases nz : blocks F 6=0
  · have cap : blocks F 5≤12 := by
      unfold F
      rw [Sharp.frequency h (by decide : 3 ≤ 5)]
      exact (Z.fiveBound (Z.restrictPack h (filter_subset _ _)) hx.le
        (fun i mi => (mem_filter.mp mi).2)).trans hx.le
    by_cases top : 12≤blocks F 5
    · have r : Pass28.Data 12 X F := ⟨d.size,d.sub,d.ap⟩
      obtain ⟨v,mv,rep⟩ := Pass28.go r (catalog12 d top) (by omega) Rated.goTwelve
      exact a.twelve _ mv X F d (Nat.zero_le _) (fun _=>by omega) rep
    have z : 11≤blocks F 5 := by omega
    obtain ⟨v,mv,rep⟩ := Fast.go d (Fast.star d z) z Fast.routeA
    exact a.eleven _ mv X F d (by omega) (by intro e;contradiction) rep
  obtain ⟨u,mu⟩ := card_pos.mp (show 0 < (F.filter fun v => v.card=6).card from Nat.pos_of_ne_zero nz)
  obtain ⟨i,mi,rfl⟩ := mem_image.mp (mem_filter.mp mu).1
  have ms : B i ∈ F := mem_image_of_mem _ mi
  have six : (B i).card=6 := (mem_filter.mp mu).2
  obtain ⟨f,hf,e⟩ := labelA hx (h.sub _ mi) six
  have one : Listed 12 X F oneSix :=
    ⟨[4032],by simp [oneSix],f,hf,by simp [e];exact ms⟩
  have pos : 1≤blocks F 6 := Nat.pos_of_ne_zero nz
  by_cases two : 2≤blocks F 6
  · have r := go d one two stepduo
    exfalso
    by_cases three : 3≤blocks F 6
    · have z := go d r three steptrio
      by_cases four : 4≤blocks F 6
      · have u := go d z four stepquad
        by_cases five : 5≤blocks F 6
        · exact stop (go d u five stepmaxFour)
        exact stop (go d u (by omega) stepquadLimit)
      exact stop (go d z (by omega) steptrioLimit)
    have o := go d r (by omega) steppairOne
    exact stop (go d o (by omega) steppairLimit)
  have b := Sharp.nineStar d ms six (by omega)
  have step := go d b pos stepstarSix
  have r := go d step (by omega) stepwithNine
  by_cases ten : 10≤blocks F 5
  · have v := go d r ten stepwithTen
    by_cases el : 11≤blocks F 5
    · exact False.elim (stop (go d v el stepfewFive))
    obtain ⟨u,m,rep⟩ := v
    exact a.ten _ m X F d (by omega) (fun _=>by omega) rep
  obtain ⟨u,m,rep⟩ := r
  exact a.nine _ m X F d (by omega) (by intro e;contradiction) rep
#check coverage
#print axioms coverage
end Mark28