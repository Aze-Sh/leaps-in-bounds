import Final29
namespace Z29Audit

def Allowed (n s : Nat) (A : Fin n → Fin n → Bool) : Prop :=
  ∀ r c : Fin s → Fin n,
    (∀ i j, r i = r j → i = j) → (∀ i j, c i = c j → i = j) →
    ∃ i j, A (r i) (c j) = false

def ZGoal (n s k : Nat) : Prop :=
  ∃ A : Fin n → Fin n → Bool, Allowed n s A ∧
    k ≤ ((List.finRange n).map fun i =>
      ((List.finRange n).filter (A i)).length).sum
def Target : Prop := ¬ ZGoal 29 3 331

theorem answer : Target := _root_.zarankiewicz29_330

theorem upper (A : Fin 29 → Fin 29 → Bool)
    (free : ∀ (r c : Fin 3 → Fin 29), Function.Injective r → Function.Injective c →
      ∃ i j, A (r i) (c j)=false) :
    ((List.finRange 29).map fun i => ((List.finRange 29).filter (A i)).length).sum ≤ 330 := by
  exact Nat.le_of_not_gt (fun bad => answer ⟨A,fun r c h g =>
    free r c (fun {_ _} e => h _ _ e) (fun {_ _} e => g _ _ e),bad⟩)
#check upper
#print axioms answer
#print axioms upper
end Z29Audit
