import SimpleT60
import SimpleT81
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle64 : Bins := [seed64,seed65,seed66,seed67,seed68,seed69,seed70,seed71,seed72,seed73,seed74,seed75,seed76,seed77,seed78,seed79,seed80,seed81,seed82,seed83,seed84,seed85,seed86,seed87,seed88,seed89,seed90,seed91,seed92,seed93,seed94,seed95]
theorem over64 : ∀ v ∈ bundle64, Fails v := by
  intro v m
  simp only [bundle64,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no64
  · exact no65
  · exact no66
  · exact no67
  · exact no68
  · exact no69
  · exact no70
  · exact no71
  · exact no72
  · exact no73
  · exact no74
  · exact no75
  · exact no76
  · exact no77
  · exact no78
  · exact no79
  · exact no80
  · exact no81
  · exact no82
  · exact no83
  · exact no84
  · exact no85
  · exact no86
  · exact no87
  · exact no88
  · exact no89
  · exact no90
  · exact no91
  · exact no92
  · exact no93
  · exact no94
  · exact no95
#print axioms over64
end Twelve
