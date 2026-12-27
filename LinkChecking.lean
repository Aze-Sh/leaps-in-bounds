import LinkFrame
open F5 Finset
namespace Cross13
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400

theorem liftFrame {k L A e s m} (p : region k L A = m) (v : Refuted m e s) :
    Frame k L A e s := frame (p.symm ▸ v)

theorem cut {m i e s m₁ m₂ e₁ s₁ : ℕ}
    (a : m₁=yes m i ∧ m₂=no m i ∧ e₁=e-(pop i 12-4) ∧ s₁=s-(pop i 12-3))
    (b : Refuted m₁ e₁ s₁) (c : Refuted m₂ e s) : Refuted m e s := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := a
  exact split b c
#print axioms cut
end Cross13
