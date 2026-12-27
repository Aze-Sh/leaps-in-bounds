import Assemble11x13
import Assemble11x47
import Assemble11x52
import Assemble11x15
import Assemble11x20
import Assemble11x25
import Assemble11x30
import Assemble11x35
import Assemble11x40
import Assemble11x45
import Assemble11x50
import Assemble11x55
import Assemble11x60
import Assemble11x65
import Assemble11x70
import Assemble11x75
import TwoFinal
open Finset Z R2
namespace Bit11
set_option maxHeartbeats 40000000
set_option maxRecDepth 75000

theorem allEleven : All := by
  intro v mv
  simp only [G28.eleven,List.mem_cons,List.not_mem_nil,or_false] at mv
  rcases mv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact clean13
  · exact clean14
  · exact clean15
  · exact clean16
  · exact clean17
  · exact clean18
  · exact clean19
  · exact clean20
  · exact clean21
  · exact clean22
  · exact clean23
  · exact clean24
  · exact clean25
  · exact clean26
  · exact clean27
  · exact clean28
  · exact clean29
  · exact clean30
  · exact clean31
  · exact clean32
  · exact clean33
  · exact clean34
  · exact clean35
  · exact clean36
  · exact clean37
  · exact clean38
  · exact clean39
  · exact clean40
  · exact clean41
  · exact clean42
  · exact clean43
  · exact clean44
  · exact clean45
  · exact clean46
  · exact clean47
  · exact clean48
  · exact clean49
  · exact clean50
  · exact clean51
  · exact clean52
  · exact clean53
  · exact clean54
  · exact clean55
  · exact clean56
  · exact clean57
  · exact clean58
  · exact clean59
  · exact clean60
  · exact clean61
  · exact clean62
  · exact clean63
  · exact clean64
  · exact clean65
  · exact clean66
  · exact clean67
  · exact clean68
  · exact clean69
  · exact clean70
  · exact clean71
  · exact clean72
  · exact clean73
  · exact clean74
  · exact clean75
  · exact clean76
  · exact clean77
  · exact clean78
  · exact clean79

theorem bound {A : Z.Mat 28} (f : Z.Free A) (m : Z.total A=311)
    (i : Fin 28) (k : R2.d A i=11)
    (l : ∀ j∈Z.row A i,8≤R2.d (Z.tr A) j) : Z.cost A i≤112 := by
  have d := Uneven.each Limit28.yes Uneven.inner Uneven.outer f (by omega)
  exact finish allEleven f m d i k l
#check bound
#print axioms bound
end Bit11
