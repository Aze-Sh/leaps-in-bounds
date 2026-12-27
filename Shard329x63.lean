import SC329
import P329x3
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z63p0 : Query := first data63
theorem t63p0 : Closed data63 31 0 z63p0 := Closed.checked 1 0x4001d00280034002000b0014001400b000c001410012000c00a8013002000700090011001e0078000800b0801b001c001c00100060032006800c001700000028230000 (by decide +kernel)
theorem complete63 : Finished data63 31 0 := ⟨by decide +kernel, by decide +kernel, t63p0⟩
#print axioms complete63
end M329
