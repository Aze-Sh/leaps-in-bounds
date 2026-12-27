import Dual
namespace LP30
open F5
set_option maxHeartbeats 60000000
set_option maxRecDepth 20000
def c6 : Cert := (.l 568 [(427,(.p 0 2)),(427,(.p 1 2)),(142,(.d 2 3))])
theorem cert6 : check [1684, 364, 227, 31] (candidates 11 4 [1684, 364, 227, 31]) 25 c6 := by decide +kernel
#print axioms cert6
end LP30
