import SC329
import P329x135
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z1260p0 : Query := first data1260
theorem t1260p0 : Closed data1260 27 0 z1260p0 := Closed.checked 1 0xd0006000a000400c801000120010003800e001a003000580080014003c2005c00a0003002a003c0010000002c004c009001800220030220000 (by decide +kernel)
theorem complete1260 : Finished data1260 27 0 := ⟨by decide +kernel, by decide +kernel, t1260p0⟩
#print axioms complete1260
end M329
