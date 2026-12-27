import Detail329x544v0
import Detail329x544v1
import Detail329x544v2
import Detail329x544v3
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
theorem t544p10 : Closed data544 197 4440 z544p10 := Closed.split 183 t544p11 t544p12
theorem t544p14 : Closed data544 197 4440 z544p14 := Closed.split 183 t544p15 t544p16
theorem t544p17 : Closed data544 197 4440 z544p17 := Closed.split 183 t544p18 t544p19
theorem t544p13 : Closed data544 197 4440 z544p13 := Closed.split 74 t544p14 t544p17
theorem t544p9 : Closed data544 197 4440 z544p9 := Closed.split 85 t544p10 t544p13
theorem t544p22 : Closed data544 197 4440 z544p22 := Closed.split 152 t544p23 t544p24
theorem t544p26 : Closed data544 197 4440 z544p26 := Closed.split 152 t544p27 t544p28
theorem t544p29 : Closed data544 197 4440 z544p29 := Closed.split 152 t544p30 t544p31
theorem t544p25 : Closed data544 197 4440 z544p25 := Closed.split 36 t544p26 t544p29
theorem t544p21 : Closed data544 197 4440 z544p21 := Closed.split 48 t544p22 t544p25
theorem t544p20 : Closed data544 197 4440 z544p20 := Closed.split 56 t544p21 t544p32
theorem t544p8 : Closed data544 197 4440 z544p8 := Closed.split 19 t544p9 t544p20
theorem t544p6 : Closed data544 197 4440 z544p6 := Closed.split 89 t544p7 t544p8
theorem t544p4 : Closed data544 197 4440 z544p4 := Closed.split 52 t544p5 t544p6
theorem t544p2 : Closed data544 197 4440 z544p2 := Closed.split 196 t544p3 t544p4
theorem t544p0 : Closed data544 197 4440 z544p0 := Closed.split 165 t544p1 t544p2
theorem complete544 : Finished data544 197 4440 := ⟨by decide +kernel, by decide +kernel, t544p0⟩
#print axioms complete544
end M329
