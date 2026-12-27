import AllTables
open Finset Z R2
namespace G30
open F5 (pop tab countEq Bucket Bins)
abbrev Pt := Fin 30
abbrev Mat30 := Z.Mat 30
def mask (x : ℕ) := (range 29).filter fun i => x.testBit i
theorem popMask (x : ℕ) : pop x 29 = (mask x).card := by
  rw [countEq,mask,card_filter]
def test (m hi r : ℕ) := tab m 19 (r-pop ((m >>> 19) &&& hi) 10)
def rejectRows (D : Bucket) (hi : ℕ) :=
  D.foldr (fun m v => test m hi 3 ||| v) 0
def wrong (D : Bucket) (hi : ℕ) :=
  D.foldr (fun m v => (test m hi 6 ||| (test m hi 4 ^^^ ((1 <<< 524288)-1))) ||| v) 0
def entries (Y : Bucket) (hi : ℕ) : ℕ :=
  Y.foldr (fun y a => if y >>> 19 == hi then (1 <<< (y &&& 524287)) ||| a else a) 0
def screen (D E Y : Bucket) (hi : ℕ) : Bool :=
  let P := tab 524287 19 (12 - pop hi 10)
  let over := if E.isEmpty then 0 else tab 524287 19 (14-pop hi 10)
  let C := over ||| rejectRows (F5.poisons D) hi ||| wrong E hi ||| entries Y hi
  P &&& C == P
def rowSet (D E Y : Bucket) (i n : ℕ) := (List.range n).all fun j => screen D E Y (i+j)

theorem splitTest {D E Y : Bucket} {i a b : ℕ}
    (l : rowSet D E Y i a) (r : rowSet D E Y (i+a) b) : rowSet D E Y i (a+b) := by
  simp only [rowSet,List.all_eq_true,List.mem_range] at *
  intro j mj
  by_cases h : j<a
  · exact l j h
  have z := r (j-a) (by omega)
  rwa [show i+a+(j-a)=i+j by omega] at z
end G30
