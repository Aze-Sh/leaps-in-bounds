import ApplyT0
import ApplyT32
import ApplyT64
import ApplyT96
import ApplyT128
import ApplyT160
import ApplyT192
import ApplyT224
import ApplyT256
import ApplyT288
import ApplyT320
import ApplyT352
import ApplyT384
import ApplyT416
import ApplyT448
import ApplyT480
import ApplyT512
import ApplyT544
import ApplyT576
import ApplyT608
import ApplyT640
import ApplyT672
import ApplyT704
import ApplyT736
import ApplyT768
import ApplyT800
import ApplyT832
import ApplyT864
import ApplyT896
import ApplyT928
import ApplyT960
import ApplyT992
import ApplyT1024
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
theorem allT : ∀ v ∈ level10, Fails v := by
  change ∀ v ∈ (((((bundle0 ++ bundle32) ++ (bundle64 ++ bundle96)) ++ ((bundle128 ++ bundle160) ++ (bundle192 ++ bundle224))) ++ (((bundle256 ++ bundle288) ++ (bundle320 ++ bundle352)) ++ ((bundle384 ++ bundle416) ++ (bundle448 ++ bundle480)))) ++ ((((bundle512 ++ bundle544) ++ (bundle576 ++ bundle608)) ++ ((bundle640 ++ bundle672) ++ (bundle704 ++ bundle736))) ++ (((bundle768 ++ bundle800) ++ (bundle832 ++ bundle864)) ++ ((bundle896 ++ bundle928) ++ (bundle960 ++ (bundle992 ++ bundle1024)))))), Fails v
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨over0,over32⟩),(List.forall_mem_append.mpr ⟨over64,over96⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨over128,over160⟩),(List.forall_mem_append.mpr ⟨over192,over224⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨over256,over288⟩),(List.forall_mem_append.mpr ⟨over320,over352⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨over384,over416⟩),(List.forall_mem_append.mpr ⟨over448,over480⟩)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨over512,over544⟩),(List.forall_mem_append.mpr ⟨over576,over608⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨over640,over672⟩),(List.forall_mem_append.mpr ⟨over704,over736⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨over768,over800⟩),(List.forall_mem_append.mpr ⟨over832,over864⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨over896,over928⟩),(List.forall_mem_append.mpr ⟨over960,(List.forall_mem_append.mpr ⟨over992,over1024⟩)⟩)⟩)⟩)⟩)⟩)
#print axioms allT
end Twelve
