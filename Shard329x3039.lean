import SC329
import P329x362
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z3039p0 : Query := first data3039
theorem t3039p0 : Closed data3039 38 0 z3039p0 := Closed.checked 1 0x240044008000c00150022003c006000a0010007800e801c00360048007000500340064009840118021003e005c00a0010001a002c0048007000c000c00100010000005800200250026004c420000 (by decide +kernel)
theorem complete3039 : Finished data3039 38 0 := ⟨by decide +kernel, by decide +kernel, t3039p0⟩
#print axioms complete3039
end M329
