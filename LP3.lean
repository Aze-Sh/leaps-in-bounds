import Dual
namespace LP30
open F5
set_option maxHeartbeats 60000000
set_option maxRecDepth 20000
def c3 : Cert := (.l 568 [(427,(.p 1 5)),(142,(.d 5 0)),(427,(.p 5 7))])
theorem cert3 : check [1585, 364, 227, 31] (candidates 11 4 [1585, 364, 227, 31]) 25 c3 := by decide +kernel
#print axioms cert3
end LP30
