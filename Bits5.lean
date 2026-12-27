import Bits5P9
namespace Packed
open F5 Mark
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
def tr5_246 : Tree := .b 99 tr5_142 tr5_245
theorem ok5_246 : run d5 mixed [1681,364,227,31] 20074494725824459794711607764844543 25 tr5_246 := by
  rw [tr5_246,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok5_142⟩,ok5_245⟩
def tr5_247 : Tree := .b 88 tr5_121 tr5_246
theorem ok5_247 : run d5 mixed [1681,364,227,31] 20074495035309469616056676489625599 25 tr5_247 := by
  rw [tr5_247,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok5_121⟩,ok5_246⟩
def tr5_248 : Tree := .b 94 tr5_108 tr5_247
theorem ok5_248 : run d5 mixed [1681,364,227,31] 20074514842350098182141074875613183 25 tr5_248 := by
  rw [tr5_248,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok5_108⟩,ok5_247⟩
def tr5_249 : Tree := .b 105 tr5_99 tr5_248
theorem ok5_249 : run d5 mixed [1681,364,227,31] 20115079661557401522988969378185215 25 tr5_249 := by
  rw [tr5_249,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok5_99⟩,ok5_248⟩
def tr5_250 : Tree := .b 85 tr5_80 tr5_249
theorem ok5_250 : run d5 mixed [1681,364,227,31] 20115079700243027750657102968782847 25 tr5_250 := by
  rw [tr5_250,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok5_80⟩,ok5_249⟩
def tr5_251 : Tree := .b 102 tr5_71 tr5_250
theorem ok5_251 : run d5 mixed [1681,364,227,31] 20120150302643940668263089781604351 25 tr5_251 := by
  rw [tr5_251,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok5_71⟩,ok5_250⟩
def tr5_252 : Tree := .b 84 tr5_52 tr5_251
theorem ok5_252 : run d5 mixed [1681,364,227,31] 20120150321986753782097156576903167 25 tr5_252 := by
  rw [tr5_252,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok5_52⟩,ok5_251⟩
def tr5_253 : Tree := .b 82 tr5_35 tr5_252
theorem ok5_253 : run d5 mixed [1681,364,227,31] 20120150326822457060555673275727871 25 tr5_253 := by
  rw [tr5_253,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok5_35⟩,ok5_252⟩
def tr5 : Tree := .b 109 tr5_14 tr5_253
theorem ok5 : run d5 mixed [1681,364,227,31] (2^d5.size-1) 25 tr5 := by
  rw [tr5,run,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide,ok5_14⟩,ok5_253⟩
theorem proved5 : route [1681,364,227,31] mixed := proveRoute equal5 joined5 valid5 ok5
#print axioms proved5
end Packed
