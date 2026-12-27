import Achieve5
open Finset Z R2
namespace F5
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
def h0 : Bucket := [62, 85, 169, 240, 338, 360, 391, 408, 587, 612, 660, 674, 780, 817, 960, 1049, 1061, 1122, 1170, 1228, 1290, 1300, 1345, 1440, 1542, 1576, 1616, 1665]
theorem agree0 : Agrees 11 h0 d0 := by decide +kernel
theorem size0 : Sized g0 := by decide +kernel
def h1 : Bucket := [60, 206, 241, 325, 354, 585, 594, 780, 816, 899, 1157, 1186, 1302, 1321, 1472, 1636, 1688, 2185, 2194, 2392, 2468, 2581, 2602, 2752, 3084, 3120, 3139, 3840]
theorem agree1 : Agrees 12 h1 d1 := by decide +kernel
theorem size1 : Sized g1 := by decide +kernel
def h2 : Bucket := [139, 172, 210, 277, 306, 332, 480, 542, 709, 809, 1130, 1201, 1414, 1539, 1572, 1672, 1872, 2164, 2371, 2456, 2577, 2632, 2722, 2820, 3085, 3090, 3264, 3360]
theorem agree2 : Agrees 12 h2 d2 := by decide +kernel
theorem size2 : Sized g2 := by decide +kernel
def h3 : Bucket := [60, 195, 212, 232, 334, 433, 601, 678, 773, 786, 1125, 1178, 1289, 1314, 1548, 1584, 1984, 2162, 2189, 2369, 2434, 2628, 2704, 2856, 3144, 3232, 3348, 3587]
theorem agree3 : Agrees 12 h3 d3 := by decide +kernel
theorem size3 : Sized g3 := by decide +kernel
def h4 : Bucket := [277, 302, 393, 466, 534, 589, 650, 689, 771, 864, 1051, 1061, 1094, 1256, 1328, 1616, 1924, 2089, 2122, 2164, 2183, 2464, 2752, 2840, 3084, 3216, 3393, 3618]
theorem agree4 : Agrees 12 h4 d4 := by decide +kernel
theorem size4 : Sized g4 := by decide +kernel
def h5 : Bucket := [85, 90, 165, 170, 355, 412, 620, 659, 774, 777, 1078, 1225, 1297, 1348, 1560, 1602, 1952, 2105, 2246, 2340, 2433, 2594, 2696, 2896, 3168, 3216, 3338, 3589]
theorem agree5 : Agrees 12 h5 d5 := by decide +kernel
theorem size5 : Sized g5 := by decide +kernel

def Catalog11 (S : Finset V) (F : Family) := Present 11 S F h0
def Catalog12 (S : Finset V) (F : Family) := Present 12 S F h1 ∨ Present 12 S F h2 ∨
    Present 12 S F h3 ∨ Present 12 S F h4 ∨ Present 12 S F h5
def AllTables := rowSet d0 g0 0 2048 ∧ rowSet d1 g1 0 2048 ∧ rowSet d2 g2 0 2048 ∧ rowSet d3 g3 0 2048 ∧ rowSet d4 g4 0 2048 ∧ rowSet d5 g5 0 2048
theorem outside11 (C : AllTables) {A : M} {i : V} {S : Finset V} (f : Free A) (k : S.card=11)
    (rep : Catalog11 S (sys A i S)) : extra A i S < 23 := by
  have z := achieve f agree0 rep (rowSound C.1 size0) v0
  have := n0
  omega

theorem outside12 (C : AllTables) {A : M} {i : V} {S : Finset V} (f : Free A) (k : S.card=12)
    (rep : Catalog12 S (sys A i S)) : extra A i S < 24 := by
  obtain ⟨_,b1,b2,b3,b4,b5⟩ := C
  rcases rep with p|p|p|p|p
  · have z := achieve f agree1 p (rowSound b1 size1) v1
    have := n1
    omega
  · have z := achieve f agree2 p (rowSound b2 size2) v2
    have := n2
    omega
  · have z := achieve f agree3 p (rowSound b3 size3) v3
    have := n3
    omega
  · have z := achieve f agree4 p (rowSound b4 size4) v4
    have := n4
    omega
  · have z := achieve f agree5 p (rowSound b5 size5) v5
    have := n5
    omega
end F5
