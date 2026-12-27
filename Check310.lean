import Enum310
open Finset Z R2
namespace D310
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000
variable {A : M} {i j : P}


def guardPair (a b : Hist) := b.T+a.Q≤a.S && a.T+b.Q≤b.S && b.maxq≤a.a && a.maxq≤b.a

def pass (a b : Hist) := if guardPair a b then witness a b else true
def testRow (a : Hist) := catalog.all (pass a)
def batch (i : ℕ) := ((catalog.drop i).take 10).all testRow
def remaining (i : ℕ) := (catalog.drop i).all testRow

theorem part {i : ℕ} (x : batch i=true) (y : remaining (i+10)=true) : remaining i=true := by
  unfold batch at x
  unfold remaining at y ⊢
  rw [←List.take_append_drop 10 (catalog.drop i),List.all_append,List.drop_drop,x,y]
  rfl

theorem finishChecked (h : remaining 0=true) : Checked := by
  unfold remaining at h
  rw [List.drop_zero] at h
  intro a ma b mb
  have p : pass a b=true := List.all_eq_true.mp (List.all_eq_true.mp h a ma) b mb
  change decide (Fits a b → Fits b a → Ending a b)=true
  apply decide_eq_true
  intro az bz
  have g : guardPair a b=true := by simp [guardPair,az.1,bz.1,az.2.1,bz.2.1]
  rw [pass,if_pos g] at p
  exact of_decide_eq_true p az bz

theorem finalBatch : remaining 350=true := by decide +kernel
theorem b0 : batch 0=true := by decide +kernel
theorem b10 : batch 10=true := by decide +kernel
theorem b20 : batch 20=true := by decide +kernel
theorem b30 : batch 30=true := by decide +kernel
theorem b40 : batch 40=true := by decide +kernel
theorem b50 : batch 50=true := by decide +kernel
theorem b60 : batch 60=true := by decide +kernel
theorem b70 : batch 70=true := by decide +kernel
theorem b80 : batch 80=true := by decide +kernel
theorem b90 : batch 90=true := by decide +kernel
theorem b100 : batch 100=true := by decide +kernel
theorem b110 : batch 110=true := by decide +kernel
theorem b120 : batch 120=true := by decide +kernel
theorem b130 : batch 130=true := by decide +kernel
theorem b140 : batch 140=true := by decide +kernel
theorem b150 : batch 150=true := by decide +kernel
theorem b160 : batch 160=true := by decide +kernel
theorem b170 : batch 170=true := by decide +kernel
theorem b180 : batch 180=true := by decide +kernel
theorem b190 : batch 190=true := by decide +kernel
theorem b200 : batch 200=true := by decide +kernel
theorem b210 : batch 210=true := by decide +kernel
theorem b220 : batch 220=true := by decide +kernel
theorem b230 : batch 230=true := by decide +kernel
theorem b240 : batch 240=true := by decide +kernel
theorem b250 : batch 250=true := by decide +kernel
theorem b260 : batch 260=true := by decide +kernel
theorem b270 : batch 270=true := by decide +kernel
theorem b280 : batch 280=true := by decide +kernel
theorem b290 : batch 290=true := by decide +kernel
theorem b300 : batch 300=true := by decide +kernel
theorem b310 : batch 310=true := by decide +kernel
theorem b320 : batch 320=true := by decide +kernel
theorem b330 : batch 330=true := by decide +kernel
theorem b340 : batch 340=true := by decide +kernel

theorem checked : Checked := by
  apply finishChecked
  apply part b0
  apply part b10
  apply part b20
  apply part b30
  apply part b40
  apply part b50
  apply part b60
  apply part b70
  apply part b80
  apply part b90
  apply part b100
  apply part b110
  apply part b120
  apply part b130
  apply part b140
  apply part b150
  apply part b160
  apply part b170
  apply part b180
  apply part b190
  apply part b200
  apply part b210
  apply part b220
  apply part b230
  apply part b240
  apply part b250
  apply part b260
  apply part b270
  apply part b280
  apply part b290
  apply part b300
  apply part b310
  apply part b320
  apply part b330
  apply part b340
  exact finalBatch

#print axioms checked
end D310
