import SimpleT306
import SimpleT326
import SimpleT346
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle320 : Bins := [seed320,seed321,seed322,seed323,seed324,seed325,seed326,seed327,seed328,seed329,seed330,seed331,seed332,seed333,seed334,seed335,seed336,seed337,seed338,seed339,seed340,seed341,seed342,seed343,seed344,seed345,seed346,seed347,seed348,seed349,seed350,seed351]
theorem over320 : ∀ v ∈ bundle320, Fails v := by
  intro v m
  simp only [bundle320,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no320
  · exact no321
  · exact no322
  · exact no323
  · exact no324
  · exact no325
  · exact no326
  · exact no327
  · exact no328
  · exact no329
  · exact no330
  · exact no331
  · exact no332
  · exact no333
  · exact no334
  · exact no335
  · exact no336
  · exact no337
  · exact no338
  · exact no339
  · exact no340
  · exact no341
  · exact no342
  · exact no343
  · exact no344
  · exact no345
  · exact no346
  · exact no347
  · exact no348
  · exact no349
  · exact no350
  · exact no351
#print axioms over320
end Twelve
