import R2Outside
import NotDense
open Finset Z
namespace R2
variable {n : ℕ}
theorem triple (A : Mat n) (h : Free A) (i x y z : Fin n)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    (out A i x ∩ out A i y ∩ out A i z).card ≤ 2 := by
  have q := (packRow (tr A) (trFree h) x).meet y (mem_erase.mpr ⟨xy.symm,mem_univ _⟩)
    z (mem_erase.mpr ⟨xz.symm,mem_univ _⟩) yz
  refine (card_le_card ?_).trans q
  intro j hj
  simp only [out,mem_inter,mem_erase] at hj
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨hj.1.1.2,hj.1.2.2⟩,mem_inter.mpr ⟨hj.1.1.2,hj.2.2⟩⟩

def Dense13 (n v : ℕ) := ∀ (A : Mat n) (i : Fin n) (S : Finset (Fin n)), Free A →
  S ⊆ row A i → S.card=13 → occ A i S=v → (∀ j ∈ S, 10 ≤ (out A i j).card) → False

theorem denseDone {n v : ℕ} (h : n=29 ∨ n=30) (w : v=4*(n-1)+21) : Dense13 n v := by
  intro A i S hf inc k eq lo
  have p := rowBound A hf i S inc
  apply notDense p k
  · simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  · rw [← occWeight,eq,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  · intro x mx
    have e : (univ.erase i).filter (fun j => x ∈ S ∩ row A j) = out A i x := by
      ext y; simp [out,mx,row,tr]
    rw [load,e]
    exact lo x mx

end R2
namespace Frozen29

def Allowed (n s : Nat) (A : Fin n → Fin n → Bool) : Prop :=
  ∀ r c : Fin s → Fin n,
    (∀ i j, r i = r j → i = j) → (∀ i j, c i = c j → i = j) →
    ∃ i j, A (r i) (c j) = false

def ZGoal (n s k : Nat) : Prop :=
  ∃ A : Fin n → Fin n → Bool, Allowed n s A ∧
    k ≤ ((List.finRange n).map fun i =>
      ((List.finRange n).filter (A i)).length).sum
def Target : Prop := ¬ ZGoal 29 3 331

end Frozen29
