import SC329
import P329x0
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z1p0 : Query := first data1
theorem t1p0 : Closed data1 49 0 z1p0 := Closed.checked 1 0x4e00580098018002e000c0048000005a0084005800a005c0088006800c0020100380054007000200100044002802a005200100158026005e00940160030002010050006c00a00070024003c0080006003e0064000801d0034008c010001e00480044230000 (by decide +kernel)
theorem complete1 : Finished data1 49 0 := ⟨by decide +kernel, by decide +kernel, t1p0⟩
#print axioms complete1
end M329
