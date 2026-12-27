import SC329
import P329x19
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z266p0 : Query := first data266
theorem t266p0 : Closed data266 24 0 z266p0 := Closed.checked 2 0x26003c0060008002400400070000001200242004400a000b002e005800500150002001800484006800700080014001800508c000000a80140026003c007000c002c0040004040020003000a000c220000000000e20004 (by decide +kernel)
theorem complete266 : Finished data266 24 0 := ⟨by decide +kernel, by decide +kernel, t266p0⟩
#print axioms complete266
end M329
