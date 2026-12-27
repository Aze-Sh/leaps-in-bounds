import SC329
import P329x201
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z1814p0 : Query := first data1814
theorem t1814p0 : Closed data1814 42 0 z1814p0 := Closed.checked 1 0x190042008000f8012000e009c01180150048008800b001d0038009400d80180022100180018001801e001200040000028004c00500028013001400440070010001e004420020002001a001600080148017001a0020230000 (by decide +kernel)
theorem complete1814 : Finished data1814 42 0 := ⟨by decide +kernel, by decide +kernel, t1814p0⟩
#print axioms complete1814
end M329
