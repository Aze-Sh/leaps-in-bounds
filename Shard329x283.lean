import SC329
import P329x22
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z283p0 : Query := first data283
theorem t283p0 : Closed data283 18 0 z283p0 := Closed.checked 1 0x100014002400280040018002c003800600121001e0004000000e001a0020001801100040024220000 (by decide +kernel)
theorem complete283 : Finished data283 18 0 := ⟨by decide +kernel, by decide +kernel, t283p0⟩
#print axioms complete283
end M329
