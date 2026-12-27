import SC329
import P329x122
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z1170p0 : Query := first data1170
theorem t1170p0 : Closed data1170 43 0 z1170p0 := Closed.checked 1 0x80000004000c200880120014000600a801400230042007c002001b002600a400f0018002c0054009001c0032009800d0017004e0094010001d0036100140014003800800120018005800c00200038008800d001e0034230000 (by decide +kernel)
theorem complete1170 : Finished data1170 43 0 := ⟨by decide +kernel, by decide +kernel, t1170p0⟩
#print axioms complete1170
end M329
