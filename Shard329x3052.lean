import SC329
import P329x1178
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z3052p0 : Query := first data3052
theorem t3052p0 : Closed data3052 29 0 z3052p0 := Closed.checked 1 0x2a007000d801a003200500098018002e005800504001800000240044007800e001a0030005800a001200200038006000a001000100010020004c420000 (by decide +kernel)
theorem complete3052 : Finished data3052 29 0 := ⟨by decide +kernel, by decide +kernel, t3052p0⟩
#print axioms complete3052
end M329
