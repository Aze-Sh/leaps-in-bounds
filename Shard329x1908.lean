import SC329
import P329x213
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z1908p0 : Query := first data1908
theorem t1908p0 : Closed data1908 41 0 z1908p0 := Closed.checked 1 0x6004c00a80110012009c010001e002e0050007800c001600342009000b000e005000400038021003e006400c0008003a0018011000e080230004000001300050008009400e000d0024002800d800100340038230000 (by decide +kernel)
theorem complete1908 : Finished data1908 41 0 := ⟨by decide +kernel, by decide +kernel, t1908p0⟩
#print axioms complete1908
end M329
