import ManySix
import StarSix
import Eight
open Finset
namespace Sharp
open Z (Pack load weight)
open F5 (Family Listed Present)
open Fast
variable {X I : Finset V} {B : V → Finset V}
theorem hist (h : Pack X I B) (hx : X.card=12) : Data X (I.image B) := by
  refine ⟨hx,?_,?_⟩
  · intro a ma
    obtain ⟨i,mi,rfl⟩ := mem_image.mp ma
    exact h.sub _ mi
  intro x mx y my ne
  obtain ⟨i,mi,rfl⟩ := mem_image.mp mx
  obtain ⟨j,mj,rfl⟩ := mem_image.mp my
  exact h.meet _ mi _ mj (fun e => ne (congrArg B e))

def freq (I : Finset V) (B : V → Finset V) (k : ℕ) := (I.filter fun j => (B j).card=k).card

theorem frequency (h : Pack X I B) {k} (hk : 3 ≤ k) :
    blocks (I.image B) k = freq I B k := by
  unfold blocks freq
  rw [filter_image]
  apply card_image_of_injOn
  intro i mi j mj eq
  by_contra ne
  have u := h.meet i (mem_filter.mp mi).1 j (mem_filter.mp mj).1 ne
  rw [← eq,inter_self,(mem_filter.mp mi).2] at u
  omega

theorem nineStar {F : Family} {S : Finset V} (d : Data X F)
    (ms : S ∈ F) (cs : S.card=6) (g : 9 ≤ blocks F 5) : Listed 12 X F F5.stars12 := by
  let P := F.filter fun t => t.card=5
  have sub : P ⊆ F := filter_subset _ _
  change 9 ≤ P.card at g
  have out (v) (m : v ∈ P) : 3 ≤ ((X \ S) ∩ v).card := by
    have h := (mem_filter.mp m).2
    have a := d.ap _ (sub m) S ms (by rintro rfl;omega)
    have e := card_sdiff_add_card_inter v S
    rw [show (X \ S) ∩ v = v \ S by
      ext x
      have t := d.sub v (sub m)
      simp only [mem_inter,mem_sdiff]; exact ⟨fun r => ⟨r.2,r.1.2⟩,fun r => ⟨⟨t r.1,r.2⟩,r.1⟩⟩]
    omega
  obtain ⟨x,mx,l⟩ : ∃ x ∈ X \ S, 5 ≤ (P.filter (x ∈ ·)).card := by
    by_contra! no
    have a := sum_le_card_nsmul (X \ S) (load P id) 4 (fun x m => Nat.le_of_lt_succ (no _ m))
    rw [Z.sumLoads,smul_eq_mul,card_sdiff_of_subset (d.sub _ ms),cs,d.size] at a
    have c := (sum_le_sum out).trans a
    rw [sum_const,smul_eq_mul] at c
    omega
  have u : P.filter (x ∈ ·) ⊆ F := (filter_subset _ _).trans sub
  have a : F5.AllOf true 12 X (P.filter (x ∈ ·)) :=
    ⟨⟨d.size,fun i mi j mj => d.ap _ (u mi) _ (u mj),
      fun i mi => ⟨d.sub i (u mi),(mem_filter.mp (mem_filter.mp mi).1).2⟩⟩,
      l,fun _ => ⟨x,(mem_sdiff.mp mx).1,fun _ m => (mem_filter.mp m).2⟩⟩
  exact F5.listedMono (F5.classify12 a) u

theorem noSix123 (h : Pack X I B) (hx : X.card=12) (hi : I.card=28)
    (w : 123 ≤ weight I B) (i) (mi : i ∈ I) : (B i).card ≤ 5 := by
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
  change weight I B ≤ 28*4+freq I B 5+2*freq I B 6 at x
  change weight I B ≤ 28*3+freq I B 4+2*freq I B 5+3*freq I B 6 at y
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
#print axioms noSix123
end Sharp