import SC329
import P329x90
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z933p0 : Query := first data933
theorem t933p0 : Closed data933 35 0 z933p0 := Closed.checked 1 0xf00170020001800c000a000e001400100010000002c2001000f8014002a00480040013001e003800c8011001a00302008800d000c0016008401000160012000c00e001b003a0030230000 (by decide +kernel)
theorem complete933 : Finished data933 35 0 := ⟨by decide +kernel, by decide +kernel, t933p0⟩
#print axioms complete933
end M329
