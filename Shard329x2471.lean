import SC329
import P329x284
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2471p0 : Query := first data2471
theorem t2471p0 : Closed data2471 29 0 z2471p0 := Closed.checked 1 0x240054007000900280034001001000260030003800b0800b0022003c0040006000a00040050019003000680058400e001b002e005800180040000001c230000 (by decide +kernel)
theorem complete2471 : Finished data2471 29 0 := ⟨by decide +kernel, by decide +kernel, t2471p0⟩
#print axioms complete2471
end M329
