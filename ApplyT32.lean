import SimpleT20
import SimpleT40
import SimpleT60
import BalanceT63
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle32 : Bins := [seed32,seed33,seed34,seed35,seed36,seed37,seed38,seed39,seed40,seed41,seed42,seed43,seed44,seed45,seed46,seed47,seed48,seed49,seed50,seed51,seed52,seed53,seed54,seed55,seed56,seed57,seed58,seed59,seed60,seed61,seed62,seed63]
theorem over32 : ∀ v ∈ bundle32, Fails v := by
  intro v m
  simp only [bundle32,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no32
  · exact no33
  · exact no34
  · exact no35
  · exact no36
  · exact no37
  · exact no38
  · exact no39
  · exact no40
  · exact no41
  · exact no42
  · exact no43
  · exact no44
  · exact no45
  · exact no46
  · exact no47
  · exact no48
  · exact no49
  · exact no50
  · exact no51
  · exact no52
  · exact no53
  · exact no54
  · exact no55
  · exact no56
  · exact no57
  · exact no58
  · exact no59
  · exact no60
  · exact no61
  · exact no62
  · exact no63
#print axioms over32
end Twelve
