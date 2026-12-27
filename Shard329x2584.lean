import SC329
import P329x299
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2584p0 : Query := first data2584
theorem t2584p0 : Closed data2584 31 0 z2584p0 := Closed.checked 1 0xc801700220030005801e003a0028002001c001410006005800a8013001e00380090005000400000050400300180028004000680090010001c00d801a0002002c230000 (by decide +kernel)
theorem complete2584 : Finished data2584 31 0 := ⟨by decide +kernel, by decide +kernel, t2584p0⟩
#print axioms complete2584
end M329
