import SC329
import P329x10
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z165p0 : Query := first data165
theorem t165p0 : Closed data165 41 0 z165p0 := Closed.checked 1 0x42003c007000c001600200018020003e00480028022003c006800c800f08017002c0054006800200280044008000a00120018002001800020000009800700221004a006c00e801c004c009c011802800480024230000 (by decide +kernel)
theorem complete165 : Finished data165 41 0 := ⟨by decide +kernel, by decide +kernel, t165p0⟩
#print axioms complete165
end M329
