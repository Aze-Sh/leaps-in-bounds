import Dual
namespace LP30
open F5
set_option maxHeartbeats 60000000
set_option maxRecDepth 20000
def c1 : Cert := (.l 360 [(1,(.c [180,184])),(1,(.c [212,216])),(1,(.c [390,394])),(270,(.c [549,553])),(270,(.c [581,585])),(90,(.c [1283,1285,1289,1313,1345])),(90,(.d 0 8)),(269,(.p 0 10)),(1,(.u 10))])
theorem cert1 : check [913, 364, 227, 31] (candidates 11 4 [913, 364, 227, 31]) 25 c1 := by decide +kernel
#print axioms cert1
end LP30
