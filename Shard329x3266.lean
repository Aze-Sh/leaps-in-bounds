import SC329
import P329x384
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z3266p0 : Query := first data3266
theorem t3266p0 : Closed data3266 45 0 z3266p0 := Closed.checked 1 0x4e006000b800f001a0018006002a003400640070009000e000c0148011004c00100090400b00130016002800d8015002400400040001004a000800e0005001c100460050000002200420078012002000500074016002b003e0034230000 (by decide +kernel)
theorem complete3266 : Finished data3266 45 0 := ⟨by decide +kernel, by decide +kernel, t3266p0⟩
#print axioms complete3266
end M329
