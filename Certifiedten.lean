import JoinP0
import JoinP30
namespace G27
set_option maxRecDepth 65000
set_option maxHeartbeats 72000000
theorem entriesten : ∀ v ∈ G27.ten, Exposed 10 104 9 v := by
  change ∀ v ∈ (box0 ++ box30), Exposed 10 104 9 v
  exact (List.forall_mem_append.mpr ⟨closed0,closed30⟩)
#print axioms entriesten
end G27
