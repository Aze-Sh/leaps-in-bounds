import SC329
import P329x317
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2696p0 : Query := first data2696
theorem t2696p0 : Closed data2696 49 0 z2696p0 := Closed.checked 1 0xa00b40150028004c008c010800c0010001c0008010000c004400780090024004420050000002b0052009c00e800e001a002800200030048005c00a802f005c00c000f80120802500400078011001a003200b000d800b0004007000c0013002c0038230000 (by decide +kernel)
theorem complete2696 : Finished data2696 49 0 := ⟨by decide +kernel, by decide +kernel, t2696p0⟩
#print axioms complete2696
end M329
