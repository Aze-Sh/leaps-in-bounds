import BalanceT1024
import BalanceT1025
import BalanceT1026
import SimpleT1022
import SimpleT1046
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle1024 : Bins := [seed1024,seed1025,seed1026,seed1027,seed1028,seed1029,seed1030,seed1031,seed1032,seed1033,seed1034,seed1035,seed1036,seed1037,seed1038,seed1039,seed1040,seed1041,seed1042,seed1043,seed1044,seed1045,seed1046,seed1047,seed1048,seed1049,seed1050,seed1051,seed1052]
theorem over1024 : ∀ v ∈ bundle1024, Fails v := by
  intro v m
  simp only [bundle1024,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no1024
  · exact no1025
  · exact no1026
  · exact no1027
  · exact no1028
  · exact no1029
  · exact no1030
  · exact no1031
  · exact no1032
  · exact no1033
  · exact no1034
  · exact no1035
  · exact no1036
  · exact no1037
  · exact no1038
  · exact no1039
  · exact no1040
  · exact no1041
  · exact no1042
  · exact no1043
  · exact no1044
  · exact no1045
  · exact no1046
  · exact no1047
  · exact no1048
  · exact no1049
  · exact no1050
  · exact no1051
  · exact no1052
#print axioms over1024
end Twelve
