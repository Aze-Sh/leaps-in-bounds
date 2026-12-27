import SC329
import P329x178
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z1636p0 : Query := first data1636
theorem t1636p0 : Closed data1636 46 0 z1636p0 := Closed.checked 1 0x27004a008c00980060052008800e800e005a008400f801c0036006800c8017003c005000b00140802a004c009000c0011000200a00100010001600b0007800d001400240040007000800300028003002a10024000000a800200560014230000 (by decide +kernel)
theorem complete1636 : Finished data1636 46 0 := ⟨by decide +kernel, by decide +kernel, t1636p0⟩
#print axioms complete1636
end M329
