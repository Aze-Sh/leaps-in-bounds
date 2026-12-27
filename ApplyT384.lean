import SimpleT366
import SimpleT386
import SimpleT406
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle384 : Bins := [seed384,seed385,seed386,seed387,seed388,seed389,seed390,seed391,seed392,seed393,seed394,seed395,seed396,seed397,seed398,seed399,seed400,seed401,seed402,seed403,seed404,seed405,seed406,seed407,seed408,seed409,seed410,seed411,seed412,seed413,seed414,seed415]
theorem over384 : ∀ v ∈ bundle384, Fails v := by
  intro v m
  simp only [bundle384,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no384
  · exact no385
  · exact no386
  · exact no387
  · exact no388
  · exact no389
  · exact no390
  · exact no391
  · exact no392
  · exact no393
  · exact no394
  · exact no395
  · exact no396
  · exact no397
  · exact no398
  · exact no399
  · exact no400
  · exact no401
  · exact no402
  · exact no403
  · exact no404
  · exact no405
  · exact no406
  · exact no407
  · exact no408
  · exact no409
  · exact no410
  · exact no411
  · exact no412
  · exact no413
  · exact no414
  · exact no415
#print axioms over384
end Twelve
