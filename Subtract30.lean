import Remainder30
import End123
open Finset Z
open F5 (extracted binsOf presentMono)
namespace Best
set_option maxHeartbeats 2400000
theorem case124 {S J : Finset F5.V} {R : F5.V → Finset F5.V}
    (h : Pack S J R) (size : S.card=12) (c : J.card=28) (u : weight J R=124) :
    F5.Listed 12 S (J.image R) F5.goals12 := by
  have sm := Sharp.noSix123 h size c (by omega)
  have b := (tw h size (by omega) (by omega)).2.1 (by omega) (by omega)
  obtain ⟨sy,inc,ep,eq⟩ := extracted h size
  have a := sum_congr (s₁:=J) rfl (f:=fun j => (R j).card)
    (g:=fun j => 4+if (R j).card=5 then 1 else 0) (by
      intro j mj;have := sm _ mj;have := b _ mj;split <;> omega)
  have e := sum_congr (s₁:=J) rfl (f:=fun j => (R j).card+(if (R j).card=4 then 1 else 0))
    (g:=fun _ => 5) (by
      intro j mj;have := sm _ mj;have := b _ mj;split <;> omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at a e
  change (∑ j ∈ J, (R j).card) = 124 at u
  rw [u,c] at a e
  have p12 : (J.filter fun i => (R i).card=5).card=12 := by
    exact (show _ = 12 from (Nat.add_left_cancel (show 28*4 + _ = 28*4+12 from a.symm)))
  have q16 : (J.filter fun i => (R i).card=4).card=16 := by
    exact Nat.add_left_cancel (show 124 + _ = 124 + 16 from e)
  have q := F5.done12 _ _ _ sy (ep.trans p12) (eq.trans q16)

  rcases q with t|t|t|t|t
  · exact ⟨F5.h1, by simp [F5.goals12],presentMono t inc⟩
  · exact ⟨F5.h2, by simp [F5.goals12],presentMono t inc⟩
  · exact ⟨F5.h3, by simp [F5.goals12],presentMono t inc⟩
  · exact ⟨F5.h4, by simp [F5.goals12],presentMono t inc⟩
  · exact ⟨F5.h5, by simp [F5.goals12],presentMono t inc⟩


def Away (cat : F5.Bins) (k : ℕ) :=
  ∀ s ∈ cat, closed (F5.poolN 12 k) s = true

theorem highOnly (routes : Sharp.Routes) (trip : Away Fast.endList 3) (two : Away F5.goals12 2)
    {X : Finset F5.V} {B : F5.V → Finset F5.V} (h : Pack X univ B) (hx : X.card=12)
    (w : weight univ B=126) (hard : Hard X (univ.image B)) (j : F5.V) :
    4 ≤ (B j).card := by
  let I := (univ : Finset F5.V).erase j
  have c : I.card=28 := by simp [I,F5.V]
  have n : (univ : Finset F5.V).card=29 := by simp [F5.V]
  have inj : Function.Injective B := fun x y e => inject126 h hx n w (mem_univ _) (mem_univ _) e
  have p := restrictPack h (erase_subset j _)
  have t := (tw p hx (by rw [c];decide) (by rw [c];decide)).1
  have eq : weight I B + (B j).card=126 := by
    rw [← w]
    exact sum_erase_add _ (fun i => (B i).card) (mem_univ j)
  change weight I B ≤ I.card*4+12 at t
  have d := Sharp.hist h hx
  have bad {cat k} (size : (B j).card=k) (rep : F5.Listed 12 X (I.image B) cat)
      (ok : Away cat k) : False := by
    obtain ⟨s,m,r⟩ := rep
    unfold I at r
    rw [image_erase inj] at r
    exact ruled d hard (B j) (mem_image_of_mem _ (mem_univ _)) size r (ok _ m)
  by_contra! small
  by_cases a : (B j).card=3
  · exact bad a (Sharp.census routes p hx c (by change weight I B=123;omega)) trip
  exact bad (by omega : (B j).card=2) (case124 p hx c (by change weight I B=124;omega)) two

theorem splitCounts {X : Finset F5.V} {B : F5.V → Finset F5.V} (h : Pack X univ B)
    (w : weight univ B=126) (sm : ∀ i, (B i).card≤5) (lo : ∀ i, 4≤(B i).card) :
    Fast.blocks (univ.image B) 5=10 ∧ Fast.blocks (univ.image B) 4=19 := by
  have s := sum_congr (s₁:=univ) (f:=fun j => (B j).card)
    (g:=fun j => 4+if (B j).card=5 then 1 else 0) rfl (by intro j _;have := sm j;have := lo j;split <;> omega)
  have t := sum_congr (s₁:=univ) (f:=fun j => (B j).card+if (B j).card=4 then 1 else 0)
    (g:=fun _ => 5) rfl (by intro j _;have := sm j;have := lo j;split <;> omega)
  have c : (univ : Finset F5.V).card=29 := by simp [F5.V]
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter,c] at s t
  rw [Sharp.frequency h (by decide : 3 ≤ 5),Sharp.frequency h (by decide : 3 ≤ 4)]
  change weight univ B = 29*4 + Sharp.freq univ B 5 at s
  change weight univ B + Sharp.freq univ B 4 = 29*5 at t
  omega
#print axioms highOnly
#print axioms splitCounts
end Best
