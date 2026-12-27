import SimpleT910
import SimpleT930
import SimpleT950
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle928 : Bins := [seed928,seed929,seed930,seed931,seed932,seed933,seed934,seed935,seed936,seed937,seed938,seed939,seed940,seed941,seed942,seed943,seed944,seed945,seed946,seed947,seed948,seed949,seed950,seed951,seed952,seed953,seed954,seed955,seed956,seed957,seed958,seed959]
theorem over928 : ∀ v ∈ bundle928, Fails v := by
  intro v m
  simp only [bundle928,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no928
  · exact no929
  · exact no930
  · exact no931
  · exact no932
  · exact no933
  · exact no934
  · exact no935
  · exact no936
  · exact no937
  · exact no938
  · exact no939
  · exact no940
  · exact no941
  · exact no942
  · exact no943
  · exact no944
  · exact no945
  · exact no946
  · exact no947
  · exact no948
  · exact no949
  · exact no950
  · exact no951
  · exact no952
  · exact no953
  · exact no954
  · exact no955
  · exact no956
  · exact no957
  · exact no958
  · exact no959
#print axioms over928
end Twelve
