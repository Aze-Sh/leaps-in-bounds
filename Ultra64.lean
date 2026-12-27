import WideOutreach
import TargetLists
import Elite16
import Elite17
import Elite18
import Elite19
import Elite20
import Elite21
import Elite22
import Elite23
namespace Narrow
open Mark F5
set_option maxHeartbeats 24000000
set_option maxRecDepth 78000
def co64 : Bins := [k11v64,k11v65,k11v66,k11v67]
theorem done64 : ∀ v ∈ co64, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co64,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit64
  · exact limit65
  · exact limit66
  · exact limit67
def co68 : Bins := [k11v68,k11v69,k11v70,k11v71]
theorem done68 : ∀ v ∈ co68, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co68,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit68
  · exact limit69
  · exact limit70
  · exact limit71
def co72 : Bins := [k11v72,k11v73,k11v74,k11v75]
theorem done72 : ∀ v ∈ co72, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co72,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit72
  · exact limit73
  · exact limit74
  · exact limit75
def co76 : Bins := [k11v76,k11v77,k11v78,k11v79]
theorem done76 : ∀ v ∈ co76, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co76,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit76
  · exact limit77
  · exact limit78
  · exact limit79
def co80 : Bins := [k11v80,k11v81,k11v82,k11v83]
theorem done80 : ∀ v ∈ co80, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co80,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit80
  · exact limit81
  · exact limit82
  · exact limit83
def co84 : Bins := [k11v84,k11v85,k11v86,k11v87]
theorem done84 : ∀ v ∈ co84, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co84,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit84
  · exact limit85
  · exact limit86
  · exact limit87
def co88 : Bins := [k11v88,k11v89,k11v90,k11v91]
theorem done88 : ∀ v ∈ co88, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co88,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit88
  · exact limit89
  · exact limit90
  · exact limit91
def co92 : Bins := [k11v92,k11v93,k11v94,k11v95]
theorem done92 : ∀ v ∈ co92, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co92,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit92
  · exact limit93
  · exact limit94
  · exact limit95
#print axioms done92
end Narrow
