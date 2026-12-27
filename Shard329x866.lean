import SC329
import P329x80
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z866p0 : Query := first data866
theorem t866p0 : Closed data866 35 0 z866p0 := Closed.checked 1 0x2800100420078008800f0018002400c80180034002c2005c00200220040004c009000e00140034004000700200030200180018000003e007400e001b0004002c00b001500280030230000 (by decide +kernel)
theorem complete866 : Finished data866 35 0 := ⟨by decide +kernel, by decide +kernel, t866p0⟩
#print axioms complete866
end M329
