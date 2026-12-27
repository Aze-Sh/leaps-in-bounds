import Detail329x1381v0
import Detail329x1381v1
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
theorem t1381p1 : Closed data1381 164 4279 z1381p1 := Closed.split 100 t1381p2 t1381p3
theorem t1381p9 : Closed data1381 164 4279 z1381p9 := Closed.split 100 t1381p10 t1381p11
theorem t1381p28 : Closed data1381 164 4279 z1381p28 := Closed.split 88 t1381p29 t1381p30
theorem t1381p26 : Closed data1381 164 4279 z1381p26 := Closed.split 127 t1381p27 t1381p28
theorem t1381p24 : Closed data1381 164 4279 z1381p24 := Closed.split 96 t1381p25 t1381p26
theorem t1381p22 : Closed data1381 164 4279 z1381p22 := Closed.split 106 t1381p23 t1381p24
theorem t1381p20 : Closed data1381 164 4279 z1381p20 := Closed.split 31 t1381p21 t1381p22
theorem t1381p18 : Closed data1381 164 4279 z1381p18 := Closed.split 100 t1381p19 t1381p20
theorem t1381p16 : Closed data1381 164 4279 z1381p16 := Closed.split 90 t1381p17 t1381p18
theorem t1381p14 : Closed data1381 164 4279 z1381p14 := Closed.split 26 t1381p15 t1381p16
theorem t1381p12 : Closed data1381 164 4279 z1381p12 := Closed.split 95 t1381p13 t1381p14
theorem t1381p8 : Closed data1381 164 4279 z1381p8 := Closed.split 94 t1381p9 t1381p12
theorem t1381p6 : Closed data1381 164 4279 z1381p6 := Closed.split 87 t1381p7 t1381p8
theorem t1381p4 : Closed data1381 164 4279 z1381p4 := Closed.split 86 t1381p5 t1381p6
theorem t1381p0 : Closed data1381 164 4279 z1381p0 := Closed.split 92 t1381p1 t1381p4
theorem complete1381 : Finished data1381 164 4279 := ⟨by decide +kernel, by decide +kernel, t1381p0⟩
#print axioms complete1381
end M329
