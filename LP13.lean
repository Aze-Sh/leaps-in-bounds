import Dual
namespace LP30
open F5
set_option maxHeartbeats 60000000
set_option maxRecDepth 20000
def c13 : Cert := (.l 392 [(99,(.c [116,180])),(99,(.c [120,184])),(99,(.c [305,306])),(49,(.c [1553,1554,1556,1560,1584])),(49,(.c [1569,1570,1584,1632,1696])),(198,(.p 4 5)),(149,(.p 4 9)),(49,(.d 4 10)),(49,(.d 5 9)),(149,(.p 5 10))])
theorem cert13 : check [1488, 812, 227, 31] (candidates 11 4 [1488, 812, 227, 31]) 25 c13 := by decide +kernel
#print axioms cert13
end LP30
