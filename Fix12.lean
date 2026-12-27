import Inner27
import Tight4
open Finset Z R2
namespace G27
abbrev V := Fin 29
open F5 (Family Listed Present)
open Fast
open Sharp (hist frequency freq nineStar)
set_option maxHeartbeats 2800000
variable {X I : Finset V} {B : V → Finset V}
def Fact12 (X I : Finset V) (B : V → Finset V) :=
  Listed 12 X (I.image B) G27.twelve ∧ 10 ≤ freq I B 5 ∧ ∀ i ∈ I, 4 ≤ (B i).card

theorem classify12 (r : Rated.Paths) (h : Pack X I B) (hx : X.card=12) (hi : I.card=26)
    (w : weight I B=116) : Fact12 X I B := by
  have bound (j) (mj : j ∈ I) : (B j).card ≤ 6 := by
    by_contra! gt
    have v := (card_le_card (h.sub _ mj)).trans hx.le
    have u := Z.heavy h hx.le (by omega) mj (by omega) (by omega)
    rw [hx,hi] at u
    generalize (B j).card=m at v u gt
    interval_cases m <;> norm_num [Nat.choose] at u <;> omega

  have d := hist h hx
  by_cases sm : ∀ j ∈ I,(B j).card≤5
  · have y := (small5 h hx.le sm).2 (by omega)
    have u := sum_congr (s₁:=I) rfl (f:=fun j => (B j).card)
      (g:=fun j => 4+if (B j).card=5 then 1 else 0)
      (by intro j mj;have := sm j mj;have := y _ mj;split <;> omega)
    have v := sum_congr (s₁:=I) rfl (f:=fun j => (B j).card+(if (B j).card=4 then 1 else 0))
      (g:=fun _ => 5)
      (by intro j mj;have := sm j mj;have := y _ mj;split <;> omega)
    rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter,hi] at u v
    change weight I B=26*4+freq I B 5 at u
    change weight I B+freq I B 4=26*5 at v
    have f5 := frequency h (k:=5) (by decide)
    have f4 := frequency h (k:=4) (by decide)
    have p := Fast.catalog12 d (by omega)
    exact ⟨Pass28.go (show Pass28.Data 12 X (I.image B) from ⟨d.size,d.sub,d.ap⟩) p
      (by omega) r.haveTwelve,by omega,y⟩
  push Not at sm
  obtain ⟨i,mi,gt⟩ := sm
  have six : (B i).card=6 := by have := bound i mi;omega
  have x := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 4+(if (B j).card=5 then 1 else 0)+2*(if (B j).card=6 then 1 else 0))
    (by intro j mj;have := bound j mj;split_ifs <;> omega)
  have y := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 3+(if (B j).card=4 then 1 else 0)+2*(if (B j).card=5 then 1 else 0)+
      3*(if (B j).card=6 then 1 else 0)) (by intro j mj;have := bound j mj;split_ifs <;> omega)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hi,← card_filter] at x y
  let F := I.image B
  change weight I B ≤ 26*4+freq I B 5+2*freq I B 6 at x
  change weight I B ≤ 26*3+freq I B 4+2*freq I B 5+3*freq I B 6 at y
  rw [← frequency h (k:=5) (by decide),← frequency h (k:=6) (by decide)] at x y
  rw [← frequency h (k:=4) (by decide)] at y
  have m : B i ∈ I.image B := mem_image_of_mem _ mi
  obtain ⟨f,hf,e⟩ := F5.labelA hx (h.sub _ mi) six
  have a : Listed 12 X (I.image B) oneSix :=
    ⟨[4032],by simp [oneSix],f,hf,by simp [e];exact ⟨_,mi,rfl⟩⟩
  have pos : 1 ≤ blocks (I.image B) 6 := card_pos.mpr ⟨_,mem_filter.mpr ⟨m,six⟩⟩
  by_cases two : 2 ≤ blocks (I.image B) 6
  · have t := go d a two stepduo
    by_cases three : 3 ≤ blocks (I.image B) 6
    · have z := go d t three steptrio
      by_cases four : 4 ≤ blocks (I.image B) 6
      · have u := go d z four stepquad
        by_cases five : 5 ≤ blocks (I.image B) 6
        · exact False.elim <| stop (go d u five stepmaxFour)
        exact False.elim <| stop (go d u (by omega) stepquadLimit)
      exact False.elim <| stop (go d z (by omega) steptrioLimit)
    have o := go d t (by omega) steppairOne
    exact False.elim <| stop (go d o (by omega) steppairLimit)
  have b := nineStar d m six (by omega)
  have q := go d b pos stepstarSix
  have r9 := go d q (by omega) stepwithNine
  by_cases ten : 10 ≤ blocks (I.image B) 5
  · have u := go d r9 ten stepwithTen
    by_cases el : 11 ≤ blocks (I.image B) 5
    · exact False.elim <| stop (go d u el stepfewFive)
    have upper (j) (mj : j ∈ I) :
        (B j).card ≤ 4+(if (B j).card=5 then 1 else 0)+2*(if (B j).card=6 then 1 else 0) := by
      have := bound j mj
      split_ifs <;> omega
    have lo (j) (mj : j ∈ I) : 4≤(B j).card := by
      by_contra! low
      have v := sum_lt_sum upper ⟨j,mj,by split_ifs <;> omega⟩
      simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hi,← card_filter] at v
      change weight I B < 26*4+freq I B 5+2*freq I B 6 at v
      rw [← frequency h (k:=5) (by decide),← frequency h (k:=6) (by decide)] at v
      omega
    have data : Pass28.Data 12 X (I.image B) := ⟨d.size,d.sub,d.ap⟩
    exact ⟨Pass28.go data u (by omega) r.haveSixBig,by rw [← frequency h (by decide)];omega,lo⟩
  · omega
#print axioms classify12
end G27
