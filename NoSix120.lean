import End123
open Finset
namespace G28
open Z (Pack weight load)
open F5 (Family Listed Present V)
open Fast
open Sharp (hist frequency freq nineStar)
variable {X I : Finset V} {B : V → Finset V}

theorem noSix120 (h : Pack X I B) (hx : X.card=12) (hi : I.card=27)
    (w : 120 ≤ weight I B) (i) (mi : i ∈ I) : (B i).card ≤ 5 := by
  have bound (j) (mj : j ∈ I) : (B j).card ≤ 6 := by
    by_contra! gt
    have v := (card_le_card (h.sub _ mj)).trans hx.le
    have u := Z.heavy h hx.le (by omega) mj (by omega) (by omega)
    rw [hx,hi] at u
    generalize (B j).card=m at v u gt
    interval_cases m <;> norm_num [Nat.choose] at u <;> omega
  by_contra! gt
  have six : (B i).card=6 := by have := bound i mi;omega
  have x := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 4+(if (B j).card=5 then 1 else 0)+2*(if (B j).card=6 then 1 else 0))
    (by intro j mj;have := bound j mj;split_ifs <;> omega)
  have y := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 3+(if (B j).card=4 then 1 else 0)+2*(if (B j).card=5 then 1 else 0)+
      3*(if (B j).card=6 then 1 else 0)) (by intro j mj;have := bound j mj;split_ifs <;> omega)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hi,← card_filter] at x y
  let F := I.image B
  change weight I B ≤ 27*4+freq I B 5+2*freq I B 6 at x
  change weight I B ≤ 27*3+freq I B 4+2*freq I B 5+3*freq I B 6 at y
  rw [← frequency h (k:=5) (by decide),← frequency h (k:=6) (by decide)] at x y
  rw [← frequency h (k:=4) (by decide)] at y
  have d := hist h hx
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
        · exact stop (go d u five stepmaxFour)
        exact stop (go d u (by omega) stepquadLimit)
      exact stop (go d z (by omega) steptrioLimit)
    have o := go d t (by omega) steppairOne
    exact stop (go d o (by omega) steppairLimit)
  have b := nineStar d m six (by omega)
  have q := go d b pos stepstarSix
  have r := go d q (by omega) stepwithNine
  by_cases ten : 10 ≤ blocks (I.image B) 5
  · have u := go d r ten stepwithTen
    by_cases el : 11 ≤ blocks (I.image B) 5
    · exact stop (go d u el stepfewFive)
    exact stop (go d u (by omega) steptenLimit)
  exact stop (go d r (by omega) stepnineLimit)
#print axioms noSix120
end G28
