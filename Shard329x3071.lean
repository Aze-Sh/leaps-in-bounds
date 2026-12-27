import SC329
import P329x1180
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z3071p0 : Query := first data3071
theorem t3071p0 : Closed data3071 31 0 z3071p0 := Closed.checked 1 0xd00190030005c002800400060008000800000141003a007000f001b002c0054009801200220040007800e001a0030005800a00120020003800600280054420000 (by decide +kernel)
theorem complete3071 : Finished data3071 31 0 := ⟨by decide +kernel, by decide +kernel, t3071p0⟩
#print axioms complete3071
end M329
