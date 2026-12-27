import SC329
import P329x342
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2867p0 : Query := first data2867
theorem t2867p0 : Closed data2867 13 0 z2867p0 := Closed.checked 1 0x12002000180020002001000000070800c00140018002800b000e0018220000 (by decide +kernel)
theorem complete2867 : Finished data2867 13 0 := ⟨by decide +kernel, by decide +kernel, t2867p0⟩
#print axioms complete2867
end M329
