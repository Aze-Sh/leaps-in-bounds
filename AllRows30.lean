import Bound348
import PieceE79Root
import PieceE84Root
import PieceE94
import PieceETinyRoot
import PieceF0
import PieceF1
import PieceF2
import PieceF3
import PieceF4
import PieceH0
import Bits0
import Bits1
import Bits2
import Bits3
import Bits4
import Bits5
import Bits6
import Bits7
import Bits8
import Bits9
import Bits10
import Bits11
import Bits12
import Bits13
import Bits14
open Finset F5
namespace Mark
set_option maxRecDepth 50000
set_option maxHeartbeats 40000000
theorem rejectWeak : ∀ s ∈ weak, lowTests s = true := by
  have e : weak.all lowTests := by decide +kernel
  exact List.all_eq_true.mp e
theorem firstRoutes : ∀ s ∈ F5.lev11_4, Packed.route s mixed := by
  intro v m
  simp only [lev11_4,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Packed.proved0
  · exact Packed.proved1
  · exact Packed.proved2
  · exact Packed.proved3
  · exact Packed.proved4
  · exact Packed.proved5
  · exact Packed.proved6
  · exact Packed.proved7
  · exact Packed.proved8
  · exact Packed.proved9
  · exact Packed.proved10
  · exact Packed.proved11
  · exact Packed.proved12
  · exact Packed.proved13
  · exact Packed.proved14
theorem routes11 : Rows11 := ⟨firstRoutes,addOne Fast.checkH0,rejectWeak⟩
#print axioms routes11
theorem account : ∀ s ∈ Fast.eleven, Fast.Move 4 18 18 s k12 := by
  intro v m
  simp only [Fast.eleven,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Fast.extendStep (by decide +kernel) Fast.checkE0
  · exact Fast.extendStep (by decide +kernel) Fast.checkE1
  · exact Fast.extendStep (by decide +kernel) Fast.checkE2
  · exact Fast.extendStep (by decide +kernel) Fast.checkE3
  · exact Fast.extendStep (by decide +kernel) Fast.checkE4
  · exact Fast.extendStep (by decide +kernel) Fast.checkE5
  · exact Fast.extendStep (by decide +kernel) Fast.checkE6
  · exact Fast.extendStep (by decide +kernel) Fast.checkE7
  · exact Fast.extendStep (by decide +kernel) Fast.checkE8
  · exact Fast.extendStep (by decide +kernel) Fast.checkE9
  · exact Fast.extendStep (by decide +kernel) Fast.checkE10
  · exact Fast.extendStep (by decide +kernel) Fast.checkE11
  · exact Fast.extendStep (by decide +kernel) Fast.checkE12
  · exact Fast.extendStep (by decide +kernel) Fast.checkE13
  · exact Fast.extendStep (by decide +kernel) Fast.checkE14
  · exact Fast.extendStep (by decide +kernel) Fast.checkE15
  · exact Fast.extendStep (by decide +kernel) Fast.checkE16
  · exact Fast.extendStep (by decide +kernel) Fast.checkE17
  · exact Fast.extendStep (by decide +kernel) Fast.checkE18
  · exact Fast.extendStep (by decide +kernel) Fast.checkE19
  · exact Fast.extendStep (by decide +kernel) Fast.checkE20
  · exact Fast.extendStep (by decide +kernel) Fast.checkE21
  · exact Fast.extendStep (by decide +kernel) Fast.checkE22
  · exact Fast.extendStep (by decide +kernel) Fast.checkE23
  · exact Fast.extendStep (by decide +kernel) Fast.checkE24
  · exact Fast.extendStep (by decide +kernel) Fast.checkE25
  · exact Fast.extendStep (by decide +kernel) Fast.checkE26
  · exact Fast.extendStep (by decide +kernel) Fast.checkE27
  · exact Fast.extendStep (by decide +kernel) Fast.checkE28
  · exact Fast.extendStep (by decide +kernel) Fast.checkE29
  · exact Fast.extendStep (by decide +kernel) Fast.checkE30
  · exact Fast.extendStep (by decide +kernel) Fast.checkE31
  · exact Fast.extendStep (by decide +kernel) Fast.checkE32
  · exact Fast.extendStep (by decide +kernel) Fast.checkE33
  · exact Fast.extendStep (by decide +kernel) Fast.checkE34
  · exact Fast.extendStep (by decide +kernel) Fast.checkE35
  · exact Fast.extendStep (by decide +kernel) Fast.checkE36
  · exact Fast.extendStep (by decide +kernel) Fast.checkE37
  · exact Fast.extendStep (by decide +kernel) Fast.checkE38
  · exact Fast.extendStep (by decide +kernel) Fast.checkE39
  · exact Fast.extendStep (by decide +kernel) Fast.checkE40
  · exact Fast.extendStep (by decide +kernel) Fast.checkE41
  · exact Fast.extendStep (by decide +kernel) Fast.checkE42
  · exact Fast.extendStep (by decide +kernel) Fast.checkE43
  · exact Fast.extendStep (by decide +kernel) Fast.checkE44
  · exact Fast.extendStep (by decide +kernel) Fast.checkE45
  · exact Fast.extendStep (by decide +kernel) Fast.checkE46
  · exact Fast.extendStep (by decide +kernel) Fast.checkE47
  · exact Fast.extendStep (by decide +kernel) Fast.checkE48
  · exact Fast.extendStep (by decide +kernel) Fast.checkE49
  · exact Fast.extendStep (by decide +kernel) Fast.checkE50
  · exact Fast.extendStep (by decide +kernel) Fast.checkE51
  · exact Fast.extendStep (by decide +kernel) Fast.checkE52
  · exact Fast.extendStep (by decide +kernel) Fast.checkE53
  · exact Fast.extendStep (by decide +kernel) Fast.checkE54
  · exact Fast.extendStep (by decide +kernel) Fast.checkE55
  · exact Fast.extendStep (by decide +kernel) Fast.checkE56
  · exact Fast.extendStep (by decide +kernel) Fast.checkE57
  · exact Fast.extendStep (by decide +kernel) Fast.checkE58
  · exact Fast.extendStep (by decide +kernel) Fast.checkE59
  · exact Fast.extendStep (by decide +kernel) Fast.checkE60
  · exact Fast.extendStep (by decide +kernel) Fast.checkE61
  · exact Fast.extendStep (by decide +kernel) Fast.checkE62
  · exact Fast.extendStep (by decide +kernel) Fast.checkE63
  · exact Fast.extendStep (by decide +kernel) Fast.checkE64
  · exact Fast.extendStep (by decide +kernel) Fast.checkE65
  · exact Fast.extendStep (by decide +kernel) Fast.checkE66
  · exact Fast.extendStep (by decide +kernel) Fast.checkE67
  · exact Fast.extendStep (by decide +kernel) Fast.checkE68
  · exact Fast.extendStep (by decide +kernel) Fast.checkE69
  · exact Fast.extendStep (by decide +kernel) Fast.checkE70
  · exact Fast.extendStep (by decide +kernel) Fast.checkE71
  · exact Fast.extendStep (by decide +kernel) Fast.checkE72
  · exact Fast.extendStep (by decide +kernel) Fast.checkE73
  · exact Fast.extendStep (by decide +kernel) Fast.checkE74
  · exact Fast.extendStep (by decide +kernel) Fast.checkE75
  · exact Fast.extendStep (by decide +kernel) Fast.checkE76
  · exact Fast.extendStep (by decide +kernel) Fast.checkE77
  · exact Fast.extendStep (by decide +kernel) Fast.checkE78
  · exact Fast.extendStep (by decide +kernel) Fast.checkE79
  · exact Fast.extendStep (by decide +kernel) Fast.checkE80
  · exact Fast.extendStep (by decide +kernel) Fast.checkE81
  · exact Fast.extendStep (by decide +kernel) Fast.checkE82
  · exact Fast.extendStep (by decide +kernel) Fast.checkE83
  · exact Fast.extendStep (by decide +kernel) Fast.checkE84
  · exact Fast.extendStep (by decide +kernel) Fast.checkE85
  · exact Fast.extendStep (by decide +kernel) Fast.checkE86
  · exact Fast.extendStep (by decide +kernel) Fast.checkE87
  · exact Fast.extendStep (by decide +kernel) Fast.checkE88
  · exact Fast.extendStep (by decide +kernel) Fast.checkE89
  · exact Fast.extendStep (by decide +kernel) Fast.checkE90
  · exact Fast.extendStep (by decide +kernel) Fast.checkE91
  · exact Fast.extendStep (by decide +kernel) Fast.checkE92
  · exact Fast.extendStep (by decide +kernel) Fast.checkE93
  · exact Fast.extendStep (by decide +kernel) Fast.checkE94
theorem secondRoutes : ∀ s ∈ F5.goals12, Add 12 s k12 := by
  intro v m
  simp only [goals12,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact addOne Fast.checkF0
  · exact addOne Fast.checkF1
  · exact addOne Fast.checkF2
  · exact addOne Fast.checkF3
  · exact addOne Fast.checkF4
theorem routes12 : Rows12 := ⟨account,secondRoutes⟩
#print axioms routes12
end Mark
