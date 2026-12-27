import Bits8P7
namespace Packed
open F5 Mark
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
def tr8_937 : Tree := .b 58 tr8_821 tr8_936
theorem ok8_937 : run d8 mixed [1353,805,227,31] 1251301700523591827034532944761847807 25 tr8_937 := by
  rw [tr8_937,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok8_821⟩,ok8_936⟩
def tr8_938 : Tree := .b 112 tr8_820 tr8_937
theorem ok8_938 : run d8 mixed [1353,805,227,31] 1256493997382126654663063441091067903 25 tr8_938 := by
  rw [tr8_938,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok8_820⟩,ok8_937⟩
def tr8_939 : Tree := .b 93 tr8_819 tr8_938
theorem ok8_939 : run d8 mixed [1353,805,227,31] 1256494007285646968946105640284061695 25 tr8_939 := by
  rw [tr8_939,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok8_819⟩,ok8_938⟩
def tr8_940 : Tree := .b 105 tr8_818 tr8_939
theorem ok8_940 : run d8 mixed [1353,805,227,31] 1256534572104854272286953534786633727 25 tr8_940 := by
  rw [tr8_940,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok8_818⟩,ok8_939⟩
def tr8_941 : Tree := .b 83 tr8_817 tr8_940
theorem ok8_941 : run d8 mixed [1353,805,227,31] 1256534572114525678843870568184283135 25 tr8_941 := by
  rw [tr8_941,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok8_817⟩,ok8_940⟩
def tr8_942 : Tree := .b 113 tr8_816 tr8_941
theorem ok8_942 : run d8 mixed [1353,805,227,31] 1266919165831595334100931560842723327 25 tr8_942 := by
  rw [tr8_942,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok8_816⟩,ok8_941⟩
def tr8_943 : Tree := .b 115 tr8_815 tr8_942
theorem ok8_943 : run d8 mixed [1353,805,227,31] 1308457540699873955129175531476484095 25 tr8_943 := by
  rw [tr8_943,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok8_815⟩,ok8_942⟩
def tr8_944 : Tree := .b 100 tr8_808 tr8_943
theorem ok8_944 : run d8 mixed [1353,805,227,31] 1308458808350474183358577028179689471 25 tr8_944 := by
  rw [tr8_944,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok8_808⟩,ok8_943⟩
def tr8_945 : Tree := .b 51 tr8_807 tr8_944
theorem ok8_945 : run d8 mixed [1353,805,227,31] 1308458808350474183360828827993374719 25 tr8_945 := by
  rw [tr8_945,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok8_807⟩,ok8_944⟩
def tr8_946 : Tree := .b 114 tr8_806 tr8_945
theorem ok8_946 : run d8 mixed [1353,805,227,31] 1329227995784613493874950813310255103 25 tr8_946 := by
  rw [tr8_946,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok8_806⟩,ok8_945⟩
def tr8_947 : Tree := .b 67 tr8_387 tr8_946
theorem ok8_947 : run d8 mixed [1353,805,227,31] 1329227995784613641448903402986668031 25 tr8_947 := by
  rw [tr8_947,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok8_387⟩,ok8_946⟩
def tr8 : Tree := .b 78 tr8_12 tr8_947
theorem ok8 : run d8 mixed [1353,805,227,31] (2^d8.size-1) 25 tr8 := by
  rw [tr8,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok8_12⟩,ok8_947⟩
theorem proved8 : route [1353,805,227,31] mixed := proveRoute equal8 joined8 valid8 ok8
#print axioms proved8
end Packed
