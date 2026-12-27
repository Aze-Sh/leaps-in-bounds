import JoinP109
import JoinP157
import JoinP205
import JoinP253
import JoinP301
import JoinP349
import JoinP397
import JoinP445
import JoinP493
import JoinP541
import JoinP589
import JoinP637
import JoinP685
import JoinP733
import JoinP781
import JoinP829
import JoinP877
import JoinP925
import JoinP973
import JoinP1021
import JoinP1069
import JoinP1117
import JoinP1165
import JoinP1213
import JoinP1261
import JoinP1309
import JoinP1357
import JoinP1405
import JoinP1453
import JoinP1501
import JoinP1549
namespace G27
set_option maxRecDepth 65000
set_option maxHeartbeats 72000000
theorem entrieseleven : ∀ v ∈ G27.eleven, Exposed 11 109 13 v := by
  change ∀ v ∈ ((((box109 ++ (box157 ++ box205)) ++ ((box253 ++ box301) ++ (box349 ++ box397))) ++ (((box445 ++ box493) ++ (box541 ++ box589)) ++ ((box637 ++ box685) ++ (box733 ++ box781)))) ++ ((((box829 ++ box877) ++ (box925 ++ box973)) ++ ((box1021 ++ box1069) ++ (box1117 ++ box1165))) ++ (((box1213 ++ box1261) ++ (box1309 ++ box1357)) ++ ((box1405 ++ box1453) ++ (box1501 ++ box1549))))), Exposed 11 109 13 v
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨closed109,(List.forall_mem_append.mpr ⟨closed157,closed205⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨closed253,closed301⟩),(List.forall_mem_append.mpr ⟨closed349,closed397⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨closed445,closed493⟩),(List.forall_mem_append.mpr ⟨closed541,closed589⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨closed637,closed685⟩),(List.forall_mem_append.mpr ⟨closed733,closed781⟩)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨closed829,closed877⟩),(List.forall_mem_append.mpr ⟨closed925,closed973⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨closed1021,closed1069⟩),(List.forall_mem_append.mpr ⟨closed1117,closed1165⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨closed1213,closed1261⟩),(List.forall_mem_append.mpr ⟨closed1309,closed1357⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨closed1405,closed1453⟩),(List.forall_mem_append.mpr ⟨closed1501,closed1549⟩)⟩)⟩)⟩)⟩)
#print axioms entrieseleven
end G27
