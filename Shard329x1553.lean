import SC329
import P329x173
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z1553p0 : Query := first data1553
theorem t1553p0 : Closed data1553 44 0 z1553p0 := Closed.checked 1 0xa80148028004e00980128024004600880108020003c007400e001b0034006400c0017002c005400a001300240044007800e001a0030005800a001200200038006000a0010001800200020000015801f002000b0410000 (by decide +kernel)
theorem complete1553 : Finished data1553 44 0 := ⟨by decide +kernel, by decide +kernel, t1553p0⟩
#print axioms complete1553
end M329
