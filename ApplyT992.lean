import SimpleT990
import BalanceT994
import BalanceT998
import BalanceT999
import BalanceT1003
import BalanceT1004
import BalanceT1008
import BalanceT1015
import BalanceT1016
import BalanceT1017
import BalanceT1018
import BalanceT1019
import BalanceT1020
import SimpleT1022
import BalanceT1023
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle992 : Bins := [seed992,seed993,seed994,seed995,seed996,seed997,seed998,seed999,seed1000,seed1001,seed1002,seed1003,seed1004,seed1005,seed1006,seed1007,seed1008,seed1009,seed1010,seed1011,seed1012,seed1013,seed1014,seed1015,seed1016,seed1017,seed1018,seed1019,seed1020,seed1021,seed1022,seed1023]
theorem over992 : ∀ v ∈ bundle992, Fails v := by
  intro v m
  simp only [bundle992,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no992
  · exact no993
  · exact no994
  · exact no995
  · exact no996
  · exact no997
  · exact no998
  · exact no999
  · exact no1000
  · exact no1001
  · exact no1002
  · exact no1003
  · exact no1004
  · exact no1005
  · exact no1006
  · exact no1007
  · exact no1008
  · exact no1009
  · exact no1010
  · exact no1011
  · exact no1012
  · exact no1013
  · exact no1014
  · exact no1015
  · exact no1016
  · exact no1017
  · exact no1018
  · exact no1019
  · exact no1020
  · exact no1021
  · exact no1022
  · exact no1023
#print axioms over992
end Twelve
