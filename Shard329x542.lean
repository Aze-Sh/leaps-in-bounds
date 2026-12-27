import SC329
import P329x48
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z542p0 : Query := first data542
theorem t542p0 : Closed data542 24 0 z542p0 := Closed.checked 1 0x540028014001c00340050002002200202002c0060017002600400040006002c00202002400000120002003c003800400060020230000 (by decide +kernel)
theorem complete542 : Finished data542 24 0 := ⟨by decide +kernel, by decide +kernel, t542p0⟩
#print axioms complete542
end M329
