import SC329
import P329x256
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2261p0 : Query := first data2261
theorem t2261p0 : Closed data2261 32 0 z2261p0 := Closed.checked 2 0x380110010006c009800a00020050006001e00141003a0010000001a0016001400f8017003800640050400b000600040048008000f0012000c00a800e001a002c230000003c0068000801c00081003a004800a0015001e0014220000000000c4001a (by decide +kernel)
theorem complete2261 : Finished data2261 32 0 := ⟨by decide +kernel, by decide +kernel, t2261p0⟩
#print axioms complete2261
end M329
