import SC329
import P329x270
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2354p0 : Query := first data2354
theorem t2354p0 : Closed data2354 34 0 z2354p0 := Closed.checked 1 0x70024006c00d0019001000140018021003a00700058400c00160022008000a80170028001000f000a0002002c2007c000000b000c00080068010001c004c004800c001e0030230000 (by decide +kernel)
theorem complete2354 : Finished data2354 34 0 := ⟨by decide +kernel, by decide +kernel, t2354p0⟩
#print axioms complete2354
end M329
