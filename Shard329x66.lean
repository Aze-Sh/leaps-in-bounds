import SC329
import P329x4
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z66p0 : Query := first data66
theorem t66p0 : Closed data66 46 0 z66p0 := Closed.checked 2 0x1c00300008007000d001400240040007000c0014002001400260048008800c001600040000010001e00582007c00d00030054008c010001e003a006c00c8017002c00b001580290050009c013002200420094012002d002e210000002500480008210000000000470017 (by decide +kernel)
theorem complete66 : Finished data66 46 0 := ⟨by decide +kernel, by decide +kernel, t66p0⟩
#print axioms complete66
end M329
