import SC329
import P329x318
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2706p0 : Query := first data2706
theorem t2706p0 : Closed data2706 31 0 z2706p0 := Closed.checked 1 0x20001002c00240040007003000440070019001410034005c0098002000a00300058006001a002800504008001d0006007800a80140038004800780000036002c230000 (by decide +kernel)
theorem complete2706 : Finished data2706 31 0 := ⟨by decide +kernel, by decide +kernel, t2706p0⟩
#print axioms complete2706
end M329
