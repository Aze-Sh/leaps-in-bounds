import JoinP58
namespace G27
set_option maxRecDepth 65000
set_option maxHeartbeats 72000000
theorem entriesfull : ∀ v ∈ G27.full, Exposed 11 110 12 v := by
  change ∀ v ∈ box58, Exposed 11 110 12 v
  exact closed58
#print axioms entriesfull
end G27
