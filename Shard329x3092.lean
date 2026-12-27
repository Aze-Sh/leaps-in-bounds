import SC329
import P329x367
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z3092p0 : Query := first data3092
theorem t3092p0 : Closed data3092 37 0 z3092p0 := Closed.checked 1 0x44005400200140024006000180010000008400b001300181003a003800f800d003200440060002000c001400400070018100480040010001c0034007800b801b0046003c005800a00120034230000 (by decide +kernel)
theorem complete3092 : Finished data3092 37 0 := ⟨by decide +kernel, by decide +kernel, t3092p0⟩
#print axioms complete3092
end M329
