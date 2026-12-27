import Bridge310
import TenDirect28
import All308
import AllBit11

open Finset Z R2

namespace D310

/-- All remaining numerical work is contained in the 12-point, weight-119
exterior certificates. The 10- and 11-point bounds and the exclusion of
weight 120 are supplied by the imported theorems. -/
theorem from119 (c : G28.Clears 12 119 19) : D310.Certificates :=
  fun A f m =>
    ⟨fun i k => Thin310.tenDirect (A:=A) (i:=i) Limit28.yes f m k,
     @Bit11.bound A f m,
     fun i k => D310.twelveCap (A:=A) (i:=i) Limit28.yes c f m k⟩

theorem force119 (c : G28.Clears 12 119 19) (M : Fin 28 → Fin 28 → Bool)
    (many : 311 ≤ (univ.filter fun p : Fin 28 × Fin 28 => M p.1 p.2=true).card) :
    ∃ R C : Finset (Fin 28), R.card=3 ∧ C.card=3 ∧
      ∀ i ∈ R, ∀ j ∈ C, M i j=true :=
  D310.force (from119 c) M many

theorem upper310 (c : G28.Clears 12 119 19) (M : Fin 28 → Fin 28 → Bool)
    (free : ¬∃ R C : Finset (Fin 28), R.card=3 ∧ C.card=3 ∧
      ∀ i ∈ R, ∀ j ∈ C, M i j=true) :
    (univ.filter fun p : Fin 28 × Fin 28 => M p.1 p.2=true).card ≤ 310 :=
  Nat.le_of_not_lt fun many => free (force119 c M many)

#check force119
#check upper310
#print axioms upper310

end D310
