import SC329
import P329x7
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z133p0 : Query := first data133
theorem t133p0 : Closed data133 18 0 z133p0 := Closed.checked 1 0xe001600200030005000800182003400600000022004000480060800f00140004003800300040018230000 (by decide +kernel)
theorem complete133 : Finished data133 18 0 := ⟨by decide +kernel, by decide +kernel, t133p0⟩
#print axioms complete133
end M329
