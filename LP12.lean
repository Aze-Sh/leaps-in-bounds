import Dual
namespace LP30
open F5
set_option maxHeartbeats 60000000
set_option maxRecDepth 20000
def c12 : Cert := (.l 399 [(299,(.c [180,184,688])),(299,(.c [561,562])),(100,(.d 5 6)),(299,(.p 5 10))])
theorem cert12 : check [1392, 812, 227, 31] (candidates 11 4 [1392, 812, 227, 31]) 25 c12 := by decide +kernel
#print axioms cert12
end LP30
