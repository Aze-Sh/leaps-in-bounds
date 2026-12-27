import Detail329x656v0
import Detail329x656v1
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
theorem t656p11 : Closed data656 213 5569 z656p11 := Closed.split 71 t656p12 t656p13
theorem t656p9 : Closed data656 213 5569 z656p9 := Closed.split 166 t656p10 t656p11
theorem t656p7 : Closed data656 213 5569 z656p7 := Closed.split 155 t656p8 t656p9
theorem t656p5 : Closed data656 213 5569 z656p5 := Closed.split 38 t656p6 t656p7
theorem t656p4 : Closed data656 213 5569 z656p4 := Closed.split 186 t656p5 t656p14
theorem t656p2 : Closed data656 213 5569 z656p2 := Closed.split 210 t656p3 t656p4
theorem t656p0 : Closed data656 213 5569 z656p0 := Closed.split 103 t656p1 t656p2
theorem complete656 : Finished data656 213 5569 := ⟨by decide +kernel, by decide +kernel, t656p0⟩
#print axioms complete656
end M329
