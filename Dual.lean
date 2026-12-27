import Price
import Data30
open Finset F5
namespace LP30
set_option maxHeartbeats 1500000
abbrev Dual := List (ℕ × Term)

def sumOf (w : Term → ℕ) : Dual → ℕ
| [] => 0
| (c,x)::l => c*w x + sumOf w l

variable {S : Finset V} {F Q : Family} {f : J → V}
theorem scoreSum (h : Labels S f) (x : ℕ) (C : Dual) :
    sumOf (score x) C ≤ sumOf (cost f (rel f x)) C := by
  induction C with
  | nil => exact le_rfl
  | cons w t ih =>
    obtain ⟨a,b⟩ := w
    rw [sumOf,sumOf]
    exact Nat.add_le_add (Nat.mul_le_mul_left a (cscore h x b)) ih

theorem sumBound (a : Shape S F) (h : Labels S f) (C : Dual) (v : C.all (fun w => proper w.2)) :
    ∑ u ∈ F, sumOf (cost f u) C ≤ sumOf bound C := by
  induction C with
  | nil => simp [sumOf]
  | cons w t ih =>
    obtain ⟨b,c⟩ := w
    rw [List.all_cons,Bool.and_eq_true] at v
    simp only [sumOf,sum_add_distrib,← mul_sum]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (costBound a h c v.1)) (ih v.2)

def Accounts (f : J → V) (F Q : Family) (s : Bucket) :=
  ∀ c : Finset V → ℕ, ∑ u ∈ F, c u = (s.map (fun x => c (rel f x))).sum + ∑ u ∈ Q, c u

def checkBound (s p : Bucket) (k low : ℕ) (C : Dual) :=
  C.all (fun z => proper z.2) &&
  p.all (fun x => decide (low ≤ sumOf (score x) C)) &&
  decide (sumOf bound C < (s.map (fun x => sumOf (score x) C)).sum + k*low)

theorem infeasible {s p : Bucket} {k low : ℕ} {C : Dual}
    (a : Shape S F) (h : Labels S f) (e : Q.card=k) (u : Accounts f F Q s) (r : room f Q p)
    (c : checkBound s p k low C) : False := by
  simp only [checkBound,Bool.and_eq_true,decide_eq_true_eq] at c
  have t := sumBound a h C c.1.1
  rw [u] at t
  have b := sum_le_sum (s:=Q) (f:=fun _ => low) (g:=fun y => sumOf (cost f y) C) (by
    intro y my
    obtain ⟨x,mx,rfl⟩ := r y my
    exact (show low ≤ sumOf (score x) C from of_decide_eq_true
      (List.all_eq_true.mp c.1.2 x mx)).trans (scoreSum h x C))
  rw [sum_const,smul_eq_mul,e] at b
  have lhs (l : Bucket) : (l.map (fun x => sumOf (score x) C)).sum ≤
      (l.map (fun x => sumOf (cost f (rel f x)) C)).sum := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (scoreSum h x C) ih
  exact c.2.not_ge ((Nat.add_le_add (lhs s) b).trans t)

inductive Cert
| z
| b (x : ℕ) (yes no : Cert)
| w (p q j : ℕ)
| l (low : ℕ) (terms : Dual)

def cat : Bins := [G30.h1,G30.h2,G30.h3,G30.h4,G30.h5,G30.h6]

def check (s p : Bucket) (k : ℕ) : Cert → Bool
| .z => decide (p.length < k)
| .b x y z => check (x::s) (p.filter (pass 11 x)) (k-1) y && check s (p.filter (· != x)) k z
| .w a b j => checkMove 11 s cat (a,b,j)
| .l a t => checkBound s p k a t

theorem sound {s p : Bucket} {k : ℕ} (a : Shape S F) (h : Labels S f) (T : Cert)
    (sub : Q ⊆ F) (e : Q.card=k) (u : Accounts f F Q s) (v : already f F s) (r : room f Q p)
    (test : check s p k T) : Listed 11 S F cat := by
  induction T generalizing Q s p k with
  | z =>
    have w : Q ⊆ (p.map (rel f)).toFinset := fun x hx =>
      List.mem_toFinset.mpr (List.mem_map.mpr (r x hx))
    have b := (card_le_card w).trans (List.toFinset_card_le _)
    rw [List.length_map,e] at b
    exact False.elim (b.not_gt (of_decide_eq_true test))
  | w a0 b0 j => exact moveOk h v (w:=(a0,b0,j)) test
  | l lo C => exact False.elim (infeasible a h e u r (C:=C) (low:=lo) test)
  | b x y z ih jh =>
    rw [check,Bool.and_eq_true] at test
    by_cases b : rel f x ∈ Q
    · refine ih (Q:=Q.erase (rel f x)) ((erase_subset _ _).trans sub)
        (by rw [card_erase_of_mem b,e]) ?_ ?_ ?_ test.1
      · intro g
        rw [u,← add_sum_erase _ _ b,List.map_cons,List.sum_cons]
        omega
      · intro t mt
        rcases List.mem_cons.mp mt with rfl|m
        · exact sub b
        exact v _ m
      · intro t mt
        obtain ⟨ne,m⟩ := mem_erase.mp mt
        obtain ⟨w,mw,eq⟩ := r t m
        exact ⟨w,List.mem_filter.mpr ⟨mw,(passOk h.1 x w).mpr
          (by rw [eq];exact a.apt _ (sub b) _ (sub m) ne.symm)⟩,eq⟩
    · apply jh sub e u v _ test.2
      intro t mt
      obtain ⟨y,my,ey⟩ := r t mt
      have ne : y ≠ x := by rintro rfl;rw [ey] at b; contradiction
      exact ⟨y,List.mem_filter.mpr ⟨my,by simp [ne]⟩,ey⟩
#print axioms sound
end LP30
