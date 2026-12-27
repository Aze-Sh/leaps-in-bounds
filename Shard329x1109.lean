import SC329
import P329x113
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z1109p0 : Query := first data1109
theorem t1109p0 : Closed data1109 48 0 z1109p0 := Closed.checked 1 0xb401480250046008400f0019002a0040007000d0018002800b0018000a0040200bc01580260048008800f801a002e003c0040007000c000000a002c00400074008840058009005c00a801400270024004c00880030002000800e00040036003c230000 (by decide +kernel)
theorem complete1109 : Finished data1109 48 0 := ⟨by decide +kernel, by decide +kernel, t1109p0⟩
#print axioms complete1109
end M329
