import SimpleT146
import SimpleT166
import SimpleT186
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle160 : Bins := [seed160,seed161,seed162,seed163,seed164,seed165,seed166,seed167,seed168,seed169,seed170,seed171,seed172,seed173,seed174,seed175,seed176,seed177,seed178,seed179,seed180,seed181,seed182,seed183,seed184,seed185,seed186,seed187,seed188,seed189,seed190,seed191]
theorem over160 : ∀ v ∈ bundle160, Fails v := by
  intro v m
  simp only [bundle160,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no160
  · exact no161
  · exact no162
  · exact no163
  · exact no164
  · exact no165
  · exact no166
  · exact no167
  · exact no168
  · exact no169
  · exact no170
  · exact no171
  · exact no172
  · exact no173
  · exact no174
  · exact no175
  · exact no176
  · exact no177
  · exact no178
  · exact no179
  · exact no180
  · exact no181
  · exact no182
  · exact no183
  · exact no184
  · exact no185
  · exact no186
  · exact no187
  · exact no188
  · exact no189
  · exact no190
  · exact no191
#print axioms over160
end Twelve
