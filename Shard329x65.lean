import SC329
import P329x4
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z65p0 : Query := first data65
theorem t65p0 : Closed data65 10 0 z65p0 := Closed.checked 1 0x80008002400300050000001820008000800700060010220000 (by decide +kernel)
theorem complete65 : Finished data65 10 0 := ⟨by decide +kernel, by decide +kernel, t65p0⟩
#print axioms complete65
end M329
