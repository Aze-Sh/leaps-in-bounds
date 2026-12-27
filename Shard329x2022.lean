import SC329
import P329x226
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2022p0 : Query := first data2022
theorem t2022p0 : Closed data2022 26 0 z2022p0 := Closed.checked 1 0x160008006000b801100180020003800808014002a00180028001002400280010003001210026002400c8010001e00380058000001a0024230000 (by decide +kernel)
theorem complete2022 : Finished data2022 26 0 := ⟨by decide +kernel, by decide +kernel, t2022p0⟩
#print axioms complete2022
end M329
