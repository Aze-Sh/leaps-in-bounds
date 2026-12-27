import Drop1
import Drop14
import Drop25
import Drop38
import Drop49
import Drop57
import Drop63
import Drop73
import Drop82
import Drop93
import Drop100
import Drop106
import Drop130
import Drop176
import Drop224
import Drop272
import Drop320
import Drop368
import Drop395
import Drop443
import Drop491
import Drop536
import Drop583
import Drop631
import Drop679
import Drop727
import Drop769
import Drop817
import Drop865
import Drop913
import Drop959
import Drop997
import Drop1045
import Drop1089
import Drop1117
import Drop1165
import Drop1202
import Drop1237
import Drop1285
import Drop1333
import Drop1381
import Drop1429
import Drop1443
import Drop1480
import Drop1506
import Drop1527
import Drop1540
import Drop1562
import Drop1575
import Drop1589
import Drop1603
import Drop1618
import Drop1634
import Drop1649
import Drop1670
import Drop1681
import Drop1694
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
theorem threeOk : Away Fast.endList 3 := by
  unfold Away
  rw [optsOk3]
  change ∀ s ∈ (((((pick1 ++ (pick14 ++ pick25)) ++ ((pick38 ++ pick49) ++ (pick57 ++ pick63))) ++ ((pick73 ++ (pick82 ++ pick93)) ++ ((pick100 ++ pick106) ++ (pick130 ++ pick176)))) ++ (((pick224 ++ (pick272 ++ pick320)) ++ ((pick368 ++ pick395) ++ (pick443 ++ pick491))) ++ ((pick536 ++ (pick583 ++ pick631)) ++ ((pick679 ++ pick727) ++ (pick769 ++ pick817))))) ++ ((((pick865 ++ (pick913 ++ pick959)) ++ ((pick997 ++ pick1045) ++ (pick1089 ++ pick1117))) ++ ((pick1165 ++ (pick1202 ++ pick1237)) ++ ((pick1285 ++ pick1333) ++ (pick1381 ++ pick1429)))) ++ (((pick1443 ++ (pick1480 ++ pick1506)) ++ ((pick1527 ++ pick1540) ++ (pick1562 ++ pick1575))) ++ (((pick1589 ++ pick1603) ++ (pick1618 ++ pick1634)) ++ ((pick1649 ++ pick1670) ++ (pick1681 ++ pick1694)))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨verified1,(List.forall_mem_append.mpr ⟨verified14,verified25⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨verified38,verified49⟩),(List.forall_mem_append.mpr ⟨verified57,verified63⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨verified73,(List.forall_mem_append.mpr ⟨verified82,verified93⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨verified100,verified106⟩),(List.forall_mem_append.mpr ⟨verified130,verified176⟩)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨verified224,(List.forall_mem_append.mpr ⟨verified272,verified320⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨verified368,verified395⟩),(List.forall_mem_append.mpr ⟨verified443,verified491⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨verified536,(List.forall_mem_append.mpr ⟨verified583,verified631⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨verified679,verified727⟩),(List.forall_mem_append.mpr ⟨verified769,verified817⟩)⟩)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨verified865,(List.forall_mem_append.mpr ⟨verified913,verified959⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨verified997,verified1045⟩),(List.forall_mem_append.mpr ⟨verified1089,verified1117⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨verified1165,(List.forall_mem_append.mpr ⟨verified1202,verified1237⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨verified1285,verified1333⟩),(List.forall_mem_append.mpr ⟨verified1381,verified1429⟩)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨verified1443,(List.forall_mem_append.mpr ⟨verified1480,verified1506⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨verified1527,verified1540⟩),(List.forall_mem_append.mpr ⟨verified1562,verified1575⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨verified1589,verified1603⟩),(List.forall_mem_append.mpr ⟨verified1618,verified1634⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨verified1649,verified1670⟩),(List.forall_mem_append.mpr ⟨verified1681,verified1694⟩)⟩)⟩)⟩)⟩)⟩)
#print axioms threeOk
end Best
