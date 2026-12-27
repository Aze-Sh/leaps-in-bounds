import CoverFamily29B
import Routes28
open Finset F5
open Z (Pack load)
namespace Cov29
theorem ordinary (remaining : CompletedFour fullDB) {X I : Finset V} {B : V → Finset V}
    (h : Pack X I B) (hx : X.card=11) (hi : I.card=28) (l : ∀ x∈X,7≤load I B x)
    (shape :
      (Fast.blocks (I.image B) 5=4 ∧ Fast.blocks (I.image B) 4=24 ∧ Fast.blocks (I.image B) 3=0) ∨
      (Fast.blocks (I.image B) 5=5 ∧ Fast.blocks (I.image B) 4=22 ∧ Fast.blocks (I.image B) 3=1) ∨
      (Fast.blocks (I.image B) 5=6 ∧ Fast.blocks (I.image B) 4=20 ∧ Fast.blocks (I.image B) 3=2)) :
    Listed 11 X (I.image B) (contents fullDB) := by
  rcases shape with ⟨p,q,_⟩|r
  · exact fromFour remaining h hx hi l p.ge q.ge
  exact fromMore tripleDone Pass28.allCases h hx hi l r
#print axioms ordinary
end Cov29
