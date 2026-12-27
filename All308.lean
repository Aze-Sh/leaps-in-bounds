import Case308x80
import Case308x81
import Case308x82
import Case308x83
import Case308x84
import Case308x85
import Case308x86
import Case308x87
import Case308x88
import Case308x89
import Case308x90
import Case308x91
import Case308x92
import Case308x93
import Case308x94
import Case308x95
import Lower28
namespace Limit28
open F5 (Bucket)
open Even G28
set_option maxHeartbeats 490000000
set_option maxRecDepth 156000
theorem rows : ∀ s ∈ G28.twelve, G28.Avoid 12 16 s := by
  intro s m
  simp only [G28.twelve,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case80
  · exact case81
  · exact case82
  · exact case83
  · exact case84
  · exact case85
  · exact case86
  · exact case87
  · exact case88
  · exact case89
  · exact case90
  · exact case91
  · exact case92
  · exact case93
  · exact case94
  · exact case95
theorem yes : G28.Clears 12 120 16 := ⟨_,G28.basis12 Fast.routeC,rows⟩
#print axioms yes
end Limit28
