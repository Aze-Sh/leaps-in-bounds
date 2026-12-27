import SC329
import P329x327
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2757p0 : Query := first data2757
theorem t2757p0 : Closed data2757 41 0 z2757p0 := Closed.checked 1 0x3e006c00680220038003c00a801400220024003800600080034200a000f0013001800840050008000000900080027000a0098011800e08020003a0048001800200340064007000b0002009400b8018002c0038230000 (by decide +kernel)
theorem complete2757 : Finished data2757 41 0 := ⟨by decide +kernel, by decide +kernel, t2757p0⟩
#print axioms complete2757
end M329
