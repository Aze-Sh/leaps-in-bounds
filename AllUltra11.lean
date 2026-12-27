import Bound348
import Ultra0
import Ultra32
import Ultra64
import Ultra96
import Ultra128
import Ultra160
import Ultra192
namespace Narrow
set_option maxHeartbeats 30000000
set_option maxRecDepth 85000
theorem all11 : ∀ v ∈ Mark.k11, Wider.Avoid 11 7 v := by
  change ∀ v ∈ (((((co0 ++ (co4 ++ co8)) ++ (co12 ++ (co16 ++ co20))) ++ ((co24 ++ (co28 ++ co32)) ++ ((co36 ++ co40) ++ (co44 ++ co48)))) ++ (((co52 ++ (co56 ++ co60)) ++ ((co64 ++ co68) ++ (co72 ++ co76))) ++ ((co80 ++ (co84 ++ co88)) ++ ((co92 ++ co96) ++ (co100 ++ co104))))) ++ ((((co108 ++ (co112 ++ co116)) ++ (co120 ++ (co124 ++ co128))) ++ ((co132 ++ (co136 ++ co140)) ++ ((co144 ++ co148) ++ (co152 ++ co156)))) ++ (((co160 ++ (co164 ++ co168)) ++ ((co172 ++ co176) ++ (co180 ++ co184))) ++ ((co188 ++ (co192 ++ co196)) ++ ((co200 ++ co204) ++ (co208 ++ co212)))))), Wider.Avoid 11 7 v
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done0,(List.forall_mem_append.mpr ⟨done4,done8⟩)⟩),(List.forall_mem_append.mpr ⟨done12,(List.forall_mem_append.mpr ⟨done16,done20⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done24,(List.forall_mem_append.mpr ⟨done28,done32⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done36,done40⟩),(List.forall_mem_append.mpr ⟨done44,done48⟩)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done52,(List.forall_mem_append.mpr ⟨done56,done60⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done64,done68⟩),(List.forall_mem_append.mpr ⟨done72,done76⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done80,(List.forall_mem_append.mpr ⟨done84,done88⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done92,done96⟩),(List.forall_mem_append.mpr ⟨done100,done104⟩)⟩)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done108,(List.forall_mem_append.mpr ⟨done112,done116⟩)⟩),(List.forall_mem_append.mpr ⟨done120,(List.forall_mem_append.mpr ⟨done124,done128⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done132,(List.forall_mem_append.mpr ⟨done136,done140⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done144,done148⟩),(List.forall_mem_append.mpr ⟨done152,done156⟩)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done160,(List.forall_mem_append.mpr ⟨done164,done168⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done172,done176⟩),(List.forall_mem_append.mpr ⟨done180,done184⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done188,(List.forall_mem_append.mpr ⟨done192,done196⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨done200,done204⟩),(List.forall_mem_append.mpr ⟨done208,done212⟩)⟩)⟩)⟩)⟩)⟩)
#print axioms all11
end Narrow
