import JoinRect0
import JoinRect64
import JoinRect128
import JoinRect192
import JoinRect256
import JoinRect320
import JoinRect384
import JoinRect448
import JoinRect512
import JoinRect576
import JoinRect640
import JoinRect704
import JoinRect768
import JoinRect832
import JoinRect896
import JoinRect960
import JoinRect1024
import JoinRect1088
import JoinRect1152
import JoinRect1216
import JoinRect1280
import JoinRect1344
import JoinRect1408
import JoinRect1472
import JoinRect1536
import JoinRect1600
import JoinRect1664
import Joint0
import Joint1435
import Joint1476
import Joint1477
import Joint1612
import Joint1660
import RouteA
import RouteB
import RouteC
import RouteD
namespace Span
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
theorem all123 : ∀ v ∈ Fast.endList, Limit 12 5 v := by
  change ∀ v ∈ ((((list0 ++ (list64 ++ list128)) ++ (list192 ++ (list256 ++ list320))) ++ ((list384 ++ (list448 ++ list512)) ++ ((list576 ++ list640) ++ (list704 ++ list768)))) ++ (((list832 ++ (list896 ++ list960)) ++ ((list1024 ++ list1088) ++ (list1152 ++ list1216))) ++ ((list1280 ++ (list1344 ++ list1408)) ++ ((list1472 ++ list1536) ++ (list1600 ++ list1664))))), Limit 12 5 v
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done0,(List.forall_mem_append.mpr ⟨done64,done128⟩)⟩),(List.forall_mem_append.mpr ⟨done192,(List.forall_mem_append.mpr ⟨done256,done320⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done384,(List.forall_mem_append.mpr ⟨done448,done512⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done576,done640⟩),(List.forall_mem_append.mpr ⟨done704,done768⟩)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done832,(List.forall_mem_append.mpr ⟨done896,done960⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done1024,done1088⟩),(List.forall_mem_append.mpr ⟨done1152,done1216⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done1280,(List.forall_mem_append.mpr ⟨done1344,done1408⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done1472,done1536⟩),(List.forall_mem_append.mpr ⟨done1600,done1664⟩)⟩)⟩)⟩)⟩)
theorem all124 : ∀ v ∈ F5.goals12, Limit 12 4 v := by
  intro v m
  simp only [F5.goals12,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact Ribbon.limit1435
  · exact Ribbon.limit1476
  · exact Ribbon.limit1477
  · exact Ribbon.limit1612
  · exact Ribbon.limit1660
theorem rowCaps : LeftCases :=
  ⟨⟨Fast.routeA,Fast.routeB,Fast.routeC,Fast.routeD⟩,Ribbon.limit0,all123,all124⟩
#print axioms rowCaps
end Span
