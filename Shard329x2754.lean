import SC329
import P329x327
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2754p0 : Query := first data2754
theorem t2754p0 : Closed data2754 39 0 z2754p0 := Closed.checked 1 0xc801b0030001c000801400220038006000b000a007c00e800d0801c0034005800480000024003c00100170014000c0068010001a1002a004c0020024003c008c0110020000c0020013002500420034230000 (by decide +kernel)
theorem complete2754 : Finished data2754 39 0 := ⟨by decide +kernel, by decide +kernel, t2754p0⟩
#print axioms complete2754
end M329
