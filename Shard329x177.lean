import Detail329x177v0
import Detail329x177v1
import Detail329x177v2
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
theorem t177p15 : Closed data177 241 4023 z177p15 := Closed.split 15 t177p16 t177p17
theorem t177p13 : Closed data177 241 4023 z177p13 := Closed.split 238 t177p14 t177p15
theorem t177p11 : Closed data177 241 4023 z177p11 := Closed.split 132 t177p12 t177p13
theorem t177p23 : Closed data177 241 4023 z177p23 := Closed.split 14 t177p24 t177p25
theorem t177p21 : Closed data177 241 4023 z177p21 := Closed.split 230 t177p22 t177p23
theorem t177p19 : Closed data177 241 4023 z177p19 := Closed.split 181 t177p20 t177p21
theorem t177p27 : Closed data177 241 4023 z177p27 := Closed.split 238 t177p28 t177p29
theorem t177p34 : Closed data177 241 4023 z177p34 := Closed.split 237 t177p35 t177p36
theorem t177p32 : Closed data177 241 4023 z177p32 := Closed.split 228 t177p33 t177p34
theorem t177p30 : Closed data177 241 4023 z177p30 := Closed.split 238 t177p31 t177p32
theorem t177p26 : Closed data177 241 4023 z177p26 := Closed.split 230 t177p27 t177p30
theorem t177p18 : Closed data177 241 4023 z177p18 := Closed.split 239 t177p19 t177p26
theorem t177p10 : Closed data177 241 4023 z177p10 := Closed.split 231 t177p11 t177p18
theorem t177p8 : Closed data177 241 4023 z177p8 := Closed.split 206 t177p9 t177p10
theorem t177p6 : Closed data177 241 4023 z177p6 := Closed.split 168 t177p7 t177p8
theorem t177p4 : Closed data177 241 4023 z177p4 := Closed.split 116 t177p5 t177p6
theorem t177p2 : Closed data177 241 4023 z177p2 := Closed.split 92 t177p3 t177p4
theorem t177p0 : Closed data177 241 4023 z177p0 := Closed.split 42 t177p1 t177p2
theorem complete177 : Finished data177 241 4023 := ⟨by decide +kernel, by decide +kernel, t177p0⟩
#print axioms complete177
end M329
