import StudyCore
import FamilyLists
import PieceB79Root
import PieceB84Root
import PieceB94
import PieceBTinyRoot
open F5
namespace Fast
set_option maxRecDepth 64000
set_option maxHeartbeats 30000000
theorem routeB : ∀ v ∈ eleven, Move 4 17 17 v endList := by
  intro v m
  simp only [eleven,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact extendStep (by decide +kernel) checkB0
  · exact extendStep (by decide +kernel) checkB1
  · exact extendStep (by decide +kernel) checkB2
  · exact extendStep (by decide +kernel) checkB3
  · exact extendStep (by decide +kernel) checkB4
  · exact extendStep (by decide +kernel) checkB5
  · exact extendStep (by decide +kernel) checkB6
  · exact extendStep (by decide +kernel) checkB7
  · exact extendStep (by decide +kernel) checkB8
  · exact extendStep (by decide +kernel) checkB9
  · exact extendStep (by decide +kernel) checkB10
  · exact extendStep (by decide +kernel) checkB11
  · exact extendStep (by decide +kernel) checkB12
  · exact extendStep (by decide +kernel) checkB13
  · exact extendStep (by decide +kernel) checkB14
  · exact extendStep (by decide +kernel) checkB15
  · exact extendStep (by decide +kernel) checkB16
  · exact extendStep (by decide +kernel) checkB17
  · exact extendStep (by decide +kernel) checkB18
  · exact extendStep (by decide +kernel) checkB19
  · exact extendStep (by decide +kernel) checkB20
  · exact extendStep (by decide +kernel) checkB21
  · exact extendStep (by decide +kernel) checkB22
  · exact extendStep (by decide +kernel) checkB23
  · exact extendStep (by decide +kernel) checkB24
  · exact extendStep (by decide +kernel) checkB25
  · exact extendStep (by decide +kernel) checkB26
  · exact extendStep (by decide +kernel) checkB27
  · exact extendStep (by decide +kernel) checkB28
  · exact extendStep (by decide +kernel) checkB29
  · exact extendStep (by decide +kernel) checkB30
  · exact extendStep (by decide +kernel) checkB31
  · exact extendStep (by decide +kernel) checkB32
  · exact extendStep (by decide +kernel) checkB33
  · exact extendStep (by decide +kernel) checkB34
  · exact extendStep (by decide +kernel) checkB35
  · exact extendStep (by decide +kernel) checkB36
  · exact extendStep (by decide +kernel) checkB37
  · exact extendStep (by decide +kernel) checkB38
  · exact extendStep (by decide +kernel) checkB39
  · exact extendStep (by decide +kernel) checkB40
  · exact extendStep (by decide +kernel) checkB41
  · exact extendStep (by decide +kernel) checkB42
  · exact extendStep (by decide +kernel) checkB43
  · exact extendStep (by decide +kernel) checkB44
  · exact extendStep (by decide +kernel) checkB45
  · exact extendStep (by decide +kernel) checkB46
  · exact extendStep (by decide +kernel) checkB47
  · exact extendStep (by decide +kernel) checkB48
  · exact extendStep (by decide +kernel) checkB49
  · exact extendStep (by decide +kernel) checkB50
  · exact extendStep (by decide +kernel) checkB51
  · exact extendStep (by decide +kernel) checkB52
  · exact extendStep (by decide +kernel) checkB53
  · exact extendStep (by decide +kernel) checkB54
  · exact extendStep (by decide +kernel) checkB55
  · exact extendStep (by decide +kernel) checkB56
  · exact extendStep (by decide +kernel) checkB57
  · exact extendStep (by decide +kernel) checkB58
  · exact extendStep (by decide +kernel) checkB59
  · exact extendStep (by decide +kernel) checkB60
  · exact extendStep (by decide +kernel) checkB61
  · exact extendStep (by decide +kernel) checkB62
  · exact extendStep (by decide +kernel) checkB63
  · exact extendStep (by decide +kernel) checkB64
  · exact extendStep (by decide +kernel) checkB65
  · exact extendStep (by decide +kernel) checkB66
  · exact extendStep (by decide +kernel) checkB67
  · exact extendStep (by decide +kernel) checkB68
  · exact extendStep (by decide +kernel) checkB69
  · exact extendStep (by decide +kernel) checkB70
  · exact extendStep (by decide +kernel) checkB71
  · exact extendStep (by decide +kernel) checkB72
  · exact extendStep (by decide +kernel) checkB73
  · exact extendStep (by decide +kernel) checkB74
  · exact extendStep (by decide +kernel) checkB75
  · exact extendStep (by decide +kernel) checkB76
  · exact extendStep (by decide +kernel) checkB77
  · exact extendStep (by decide +kernel) checkB78
  · exact extendStep (by decide +kernel) checkB79
  · exact extendStep (by decide +kernel) checkB80
  · exact extendStep (by decide +kernel) checkB81
  · exact extendStep (by decide +kernel) checkB82
  · exact extendStep (by decide +kernel) checkB83
  · exact extendStep (by decide +kernel) checkB84
  · exact extendStep (by decide +kernel) checkB85
  · exact extendStep (by decide +kernel) checkB86
  · exact extendStep (by decide +kernel) checkB87
  · exact extendStep (by decide +kernel) checkB88
  · exact extendStep (by decide +kernel) checkB89
  · exact extendStep (by decide +kernel) checkB90
  · exact extendStep (by decide +kernel) checkB91
  · exact extendStep (by decide +kernel) checkB92
  · exact extendStep (by decide +kernel) checkB93
  · exact extendStep (by decide +kernel) checkB94
#print axioms routeB
end Fast
