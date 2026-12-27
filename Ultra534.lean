import WideOutreach
import TargetLists
import Elite133
import Elite134
import Elite135
import Elite136
namespace Narrow
open Mark F5
set_option maxHeartbeats 24000000
set_option maxRecDepth 78000
def co534 : Bins := [k12v320,k12v321,k12v322,k12v323]
theorem done534 : ∀ v ∈ co534, Wider.Avoid 12 10 v := by
  intro v m
  simp only [co534,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit534
  · exact limit535
  · exact limit536
  · exact limit537
def co538 : Bins := [k12v324,k12v325,k12v326,k12v327]
theorem done538 : ∀ v ∈ co538, Wider.Avoid 12 10 v := by
  intro v m
  simp only [co538,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit538
  · exact limit539
  · exact limit540
  · exact limit541
def co542 : Bins := [k12v328,k12v329,k12v330]
theorem done542 : ∀ v ∈ co542, Wider.Avoid 12 10 v := by
  intro v m
  simp only [co542,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact limit542
  · exact limit543
  · exact limit544
#print axioms done542
end Narrow
