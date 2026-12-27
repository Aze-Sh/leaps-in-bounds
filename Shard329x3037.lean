import SC329
import P329x362
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z3037p0 : Query := first data3037
theorem t3037p0 : Closed data3037 44 0 z3037p0 := Closed.checked 1 0x800200060010002800600100024006800f0020004400684003800b001800380098014002c005c00c001a0036007000e801e003e00800108022002410014004800a8019004600900128026004e00a0014802a00560034230000 (by decide +kernel)
theorem complete3037 : Finished data3037 44 0 := ⟨by decide +kernel, by decide +kernel, t3037p0⟩
#print axioms complete3037
end M329
