import SC329
import P329x249
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2198p0 : Query := first data2198
theorem t2198p0 : Closed data2198 44 0 z2198p0 := Closed.checked 1 0x60008002a005200a00138017001e002c0040020003e007800e001a00020058008801208014001a0030005002b0042007400d8019002a004c009000e000000100030003000400482008c0048007004400900130005004a0020230000 (by decide +kernel)
theorem complete2198 : Finished data2198 44 0 := ⟨by decide +kernel, by decide +kernel, t2198p0⟩
#print axioms complete2198
end M329
