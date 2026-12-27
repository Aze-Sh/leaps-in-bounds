import SC329
import P329x325
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2743p0 : Query := first data2743
theorem t2743p0 : Closed data2743 36 0 z2743p0 := Closed.checked 1 0x7800d801a00320060008001c0026008400b8015004600302001400580070018002800200160012002000a00060000003020038010001f0022003c001001d00440048006800300020030230000 (by decide +kernel)
theorem complete2743 : Finished data2743 36 0 := ⟨by decide +kernel, by decide +kernel, t2743p0⟩
#print axioms complete2743
end M329
