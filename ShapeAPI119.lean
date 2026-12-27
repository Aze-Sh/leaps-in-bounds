import FamilyLists
import StarSix
import Atlas27

namespace Mark28

/-- Extend the listed heavy skeleton. A triple is required only for the
cases where the total weight leaves a one-unit deficit below four. -/
def Extension (n : ℕ) (addTriple : Bool) (seed : F5.Bucket) (K : F5.Bins) : Prop :=
  ∀ (X : Finset F5.V) (F : F5.Family), Fast.Data X F →
    n ≤ Fast.blocks F 4 → (addTriple = true → 1 ≤ Fast.blocks F 3) →
    F5.Present 12 X F seed → F5.Listed 12 X F K

structure ShapeSteps (K : F5.Bins) : Prop where
  eleven : ∀ s ∈ Fast.eleven, Extension 16 false s K
  twelve : ∀ s ∈ G27.twelve, Extension 0 true s K
  nine : ∀ s ∈ Fast.withNine, Extension 17 false s K
  ten : ∀ s ∈ Fast.withTen, Extension 15 true s K

end Mark28
