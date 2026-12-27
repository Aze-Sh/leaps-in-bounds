import SC329
import P329x1172
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2821p0 : Query := first data2821
theorem t2821p0 : Closed data2821 35 0 z2821p0 := Closed.checked 1 0x1100210038008000f001b002c007c00e801a0032005400b80140030003c200140018001000000480088010001e0038006800c001600280048008000e0018002000200260050420000 (by decide +kernel)
theorem complete2821 : Finished data2821 35 0 := ⟨by decide +kernel, by decide +kernel, t2821p0⟩
#print axioms complete2821
end M329
