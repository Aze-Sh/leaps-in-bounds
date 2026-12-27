import JoinP68
import JoinP92
namespace G27
set_option maxRecDepth 65000
set_option maxHeartbeats 72000000
theorem entriestwelve : ∀ v ∈ G27.twelve, Exposed 12 116 15 v := by
  change ∀ v ∈ (box68 ++ box92), Exposed 12 116 15 v
  exact (List.forall_mem_append.mpr ⟨closed68,closed92⟩)
#print axioms entriestwelve
end G27
