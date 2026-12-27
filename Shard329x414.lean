import SC329
import P329x35
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z414p0 : Query := first data414
theorem t414p0 : Closed data414 41 0 z414p0 := Closed.checked 1 0x2e003400f80230022002800f0025004000700098012004e009000a000f080220020006400c000e002c0020003801d000c00a0002000c080150016000000d00210018003c00480020002006c0018005004c0038230000 (by decide +kernel)
theorem complete414 : Finished data414 41 0 := ⟨by decide +kernel, by decide +kernel, t414p0⟩
#print axioms complete414
end M329
