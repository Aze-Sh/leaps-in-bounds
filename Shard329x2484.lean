import SC329
import P329x287
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2484p0 : Query := first data2484
theorem t2484p0 : Closed data2484 42 0 z2484p0 := Closed.checked 1 0x500280054007000d0018000c000801f002e00580020027001a1001e0084010001e003a007000d80130030008800d0019002400440130010002010004009401480230048002c003800a00100000003000900500034230000 (by decide +kernel)
theorem complete2484 : Finished data2484 42 0 := ⟨by decide +kernel, by decide +kernel, t2484p0⟩
#print axioms complete2484
end M329
