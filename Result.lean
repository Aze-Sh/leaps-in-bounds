import Caps
import Global
import Eleven
import Cert
open Finset
namespace Z
set_option maxHeartbeats 2000000
theorem allBounds (n : ℕ) (hn : 28 ≤ n) (hu : n ≤ 30) :
    Bound n 15 (4*(n-1)+60) 1 := by
  intro X I B h hi
  have a : X.card ≤ 30 := (card_le_univ X).trans (by simpa)
  have lg : 27 ≤ I.card := by omega
  have sm : I.card ≤ 29 := by omega
  rw [← hi,one_mul,one_mul]
  by_cases e : X.card ≤ 9
  · have u := smallK h e
    generalize X.card = r at e u ⊢
    interval_cases r <;> norm_num [Nat.choose] at u ⊢ <;> omega
  by_cases last : 13 ≤ X.card
  · have u := grow h last fun s D p c => thirt p c lg sm
    generalize X.card = k at a last u ⊢
    generalize I.card = l at lg sm u ⊢
    interval_cases l <;> interval_cases k <;> norm_num at u ⊢ <;> omega
  by_cases t : X.card=12
  · have u := (tw h t lg sm).1
    rw [t]; omega
  by_cases six : ∃ j ∈ I, 6 ≤ (B j).card
  · obtain ⟨j,mj,cj⟩ := six
    have u := heavy h (by omega) (by omega) mj cj (by omega)
    have v := card_le_card (h.sub j mj)
    have x : X.card=10 ∨ X.card=11 := by omega
    rcases x with x|x <;> rw [x] at v u ⊢ <;>
      generalize (B j).card = l at cj v u <;> interval_cases l <;> norm_num [Nat.choose] at u ⊢ <;> omega
  push Not at six
  by_cases x : X.card=10
  · have b := ten h x (by omega) (fun i mi => Nat.le_of_lt_succ (six i mi))
    rw [x]; omega
  · have l : X.card=11 := by omega
    have b := eleven node0_0 h l lg (fun i mi => Nat.le_of_lt_succ (six i mi))
    rw [l]; omega
end Z

def Allowed (n s : Nat) (A : Fin n → Fin n → Bool) : Prop :=
  ∀ r c : Fin s → Fin n,
    (∀ i j, r i = r j → i = j) → (∀ i j, c i = c j → i = j) →
    ∃ i j, A (r i) (c j) = false

def ZGoal (n s k : Nat) : Prop :=
  ∃ A : Fin n → Fin n → Bool, Allowed n s A ∧
    k ≤ ((List.finRange n).map fun i =>
      ((List.finRange n).filter (A i)).length).sum

theorem mainBound (n k : ℕ) (l : 28 ≤ n) (u : n ≤ 30)
    (strict : n * (4*(n-1)+60) < 15*k) : ¬ ZGoal n 3 k := by
  rintro ⟨A,ha,t⟩
  have hf : Z.Free A := fun r c h g => ha r c (fun _ _ => @h _ _) (fun _ _ => @g _ _)
  have e := Z.finalBound hf (Z.allBounds n l u)
  have eq (r : Fin n) : ((List.finRange n).filter (A r)).length = (Z.row A r).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter (A r))]
    congr 1
    ext c
    simp [Z.row]
  simp_rw [eq] at t
  rw [← List.sum_toFinset _ (List.nodup_finRange n),show (List.finRange n).toFinset = univ by ext; simp] at t
  change k ≤ Z.total A at t
  omega

theorem z28 : ¬ ZGoal 28 3 314 := mainBound 28 314 (by decide) (by decide) (by decide)
theorem z29 : ¬ ZGoal 29 3 333 := mainBound 29 333 (by decide) (by decide) (by decide)
theorem preliminary30 : ¬ ZGoal 30 3 353 := mainBound 30 353 (by decide) (by decide) (by decide)
