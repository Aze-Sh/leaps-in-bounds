import Combine11
import GroupEven70
import I11N70
import GroupEven71
import I11N71
import GroupEven72
import I11N72
import GroupEven73
import I11N73
import GroupEven74
import I11N74
open Even G28
namespace Bit11
set_option maxRecDepth 105000
set_option maxHeartbeats 140000000
theorem data70 : Source dd70 yy70 1342 I11.p70 I11.g70 := sourceOk I11.in70
theorem old70x0 : Safe dd70 yy70 67708962 2 := useOld (by decide) small70 proof70g0 (by decide +kernel)
theorem old70x1 : Safe dd70 yy70 68226180 2 := useOld (by decide) small70 proof70g1 (by decide +kernel)
theorem old70x2 : Safe dd70 yy70 53061675 2 := useOld (by decide) small70 proof70g2 (by decide +kernel)
theorem old70x3 : Safe dd70 yy70 103361099 2 := useOld (by decide) small70 proof70g3 (by decide +kernel)
theorem old70x4 : Safe dd70 yy70 56796299 2 := useOld (by decide) small70 proof70g4 (by decide +kernel)
theorem old70x5 : Safe dd70 yy70 102404755 2 := useOld (by decide) small70 proof70g5 (by decide +kernel)
theorem old70x6 : Safe dd70 yy70 54054957 2 := useOld (by decide) small70 proof70g6 (by decide +kernel)
theorem old70x7 : Safe dd70 yy70 102075469 2 := useOld (by decide) small70 proof70g7 (by decide +kernel)
theorem old70x8 : Safe dd70 yy70 53578893 2 := useOld (by decide) small70 proof70g8 (by decide +kernel)
theorem old70x9 : Safe dd70 yy70 103167029 2 := useOld (by decide) small70 proof70g9 (by decide +kernel)
theorem old70x10 : Safe dd70 yy70 102077222 2 := useOld (by decide) small70 proof70g10 (by decide +kernel)
theorem old70x11 : Safe dd70 yy70 103164806 2 := useOld (by decide) small70 proof70g11 (by decide +kernel)
theorem old70x12 : Safe dd70 yy70 76814194 2 := useOld (by decide) small70 proof70g12 (by decide +kernel)
theorem old70x13 : Safe dd70 yy70 76424148 2 := useOld (by decide) small70 proof70g13 (by decide +kernel)
def use70 : List (ℕ×ℕ) := [(67708962,2),(68226180,2),(53061675,2),(103361099,2),(56796299,2),(102404755,2),(54054957,2),(102075469,2),(53578893,2),(103167029,2),(102077222,2),(103164806,2),(76814194,2),(76424148,2)]
theorem checkTerms70 : Even.tested yy70 use70 := by decide +kernel
theorem parts70 : Roots dd70 yy70 use70 :=
  rpart old70x0 (
   rpart old70x1 (
   rpart old70x2 (
   rpart old70x3 (
   rpart old70x4 (
   rpart old70x5 (
   rpart old70x6 (
   rpart old70x7 (
   rpart old70x8 (
   rpart old70x9 (
   rpart old70x10 (
   rpart old70x11 (
   rpart old70x12 (
   rpart old70x13 (
   rend))))))))))))))
theorem clean70 : Bit11.Avoid hh70 := Bit11.exclude agree70 cover70 (heavy checkTerms70 parts70) (by intro _;decide +kernel)
#print axioms clean70
theorem data71 : Source dd71 yy71 1064 I11.p71 I11.g71 := sourceOk I11.in71
theorem old71x2 : Safe dd71 yy71 48538290 2 := useOld (by decide) small71 proof71g2 (by decide +kernel)
theorem old71x3 : Safe dd71 yy71 45356850 2 := useOld (by decide) small71 proof71g3 (by decide +kernel)
theorem old71x4 : Safe dd71 yy71 42844882 2 := useOld (by decide) small71 proof71g4 (by decide +kernel)
theorem old71x5 : Safe dd71 yy71 47473490 2 := useOld (by decide) small71 proof71g5 (by decide +kernel)
theorem cell71x0 : Safe dd71 yy71 85088429 2 := atRoot data71 I11.b71x0
theorem cell71x1 : Safe dd71 yy71 85608621 2 := atRoot data71 I11.b71x1
theorem cell71x2 : Safe dd71 yy71 86150477 2 := atRoot data71 I11.b71x2
theorem cell71x3 : Safe dd71 yy71 86214989 2 := atRoot data71 I11.b71x3
theorem cell71x4 : Safe dd71 yy71 85612713 2 := atRoot data71 I11.b71x4
theorem cell71x5 : Safe dd71 yy71 86216009 2 := atRoot data71 I11.b71x5
def use71 : List (ℕ×ℕ) := [(48538290,2),(45356850,2),(42844882,2),(47473490,2),(85088429,2),(85608621,2),(86150477,2),(86214989,2),(85612713,2),(86216009,2)]
theorem checkTerms71 : Even.tested yy71 use71 := by decide +kernel
theorem parts71 : Roots dd71 yy71 use71 :=
  rpart old71x2 (
   rpart old71x3 (
   rpart old71x4 (
   rpart old71x5 (
   rpart cell71x0 (
   rpart cell71x1 (
   rpart cell71x2 (
   rpart cell71x3 (
   rpart cell71x4 (
   rpart cell71x5 (
   rend))))))))))
theorem clean71 : Bit11.Avoid hh71 := Bit11.exclude agree71 cover71 (heavy checkTerms71 parts71) (by intro _;decide +kernel)
#print axioms clean71
theorem data72 : Source dd72 yy72 352 I11.p72 I11.g72 := sourceOk I11.in72
theorem parts72 : fall dd72 yy72 I11.p72 I11.r72 :=
  fend
theorem clean72 : Bit11.Avoid hh72 := Bit11.exclude agree72 cover72 (residue data72 I11.rb72 parts72) (by decide)
#print axioms clean72
theorem data73 : Source dd73 yy73 821 I11.p73 I11.g73 := sourceOk I11.in73
theorem parts73 : fall dd73 yy73 I11.p73 I11.r73 :=
  fend
theorem clean73 : Bit11.Avoid hh73 := Bit11.exclude agree73 cover73 (residue data73 I11.rb73 parts73) (by decide)
#print axioms clean73
theorem data74 : Source dd74 yy74 1406 I11.p74 I11.g74 := sourceOk I11.in74
theorem old74x0 : Safe dd74 yy74 75760240 2 := useOld (by decide) small74 proof74g0 (by decide +kernel)
theorem old74x1 : Safe dd74 yy74 8651384 2 := useOld (by decide) small74 proof74g1 (by decide +kernel)
theorem old74x5 : Safe dd74 yy74 77760919 2 := useOld (by decide) small74 proof74g5 (by decide +kernel)
theorem old74x6 : Safe dd74 yy74 102335317 2 := useOld (by decide) small74 proof74g6 (by decide +kernel)
theorem old74x7 : Safe dd74 yy74 103036086 2 := useOld (by decide) small74 proof74g7 (by decide +kernel)
theorem old74x8 : Safe dd74 yy74 68953724 2 := useOld (by decide) small74 proof74g8 (by decide +kernel)
theorem old74x9 : Safe dd74 yy74 86873612 2 := useOld (by decide) small74 proof74g9 (by decide +kernel)
theorem old74x10 : Safe dd74 yy74 76425012 2 := useOld (by decide) small74 proof74g10 (by decide +kernel)
theorem old74x11 : Safe dd74 yy74 77336276 2 := useOld (by decide) small74 proof74g11 (by decide +kernel)
theorem old74x12 : Safe dd74 yy74 85203704 2 := useOld (by decide) small74 proof74g12 (by decide +kernel)
theorem old74x13 : Safe dd74 yy74 84353912 2 := useOld (by decide) small74 proof74g13 (by decide +kernel)
theorem cell74x0 : Safe dd74 yy74 28412059 2 := atRoot data74 I11.b74x0
theorem cell74x1 : Safe dd74 yy74 32022683 2 := atRoot data74 I11.b74x1
theorem cell74x2 : Safe dd74 yy74 28362011 2 := atRoot data74 I11.b74x2
theorem cell74x3 : Safe dd74 yy74 27439387 2 := atRoot data74 I11.b74x3
theorem cell74x4 : Safe dd74 yy74 84973401 2 := atRoot data74 I11.b74x4
theorem cell74x5 : Safe dd74 yy74 85037913 2 := atRoot data74 I11.b74x5
theorem cell74x6 : Safe dd74 yy74 85006185 2 := atRoot data74 I11.b74x6
theorem cell74x7 : Safe dd74 yy74 85038889 2 := atRoot data74 I11.b74x7
theorem cell74x8 : Safe dd74 yy74 85038921 2 := atRoot data74 I11.b74x8
theorem cell74x9 : Safe dd74 yy74 86323386 2 := atRoot data74 I11.b74x9
theorem cell74x10 : Safe dd74 yy74 86843578 2 := atRoot data74 I11.b74x10
theorem cell74x11 : Safe dd74 yy74 84750570 2 := atRoot data74 I11.b74x11
theorem cell74x12 : Safe dd74 yy74 86847658 2 := atRoot data74 I11.b74x12
theorem cell74x13 : Safe dd74 yy74 86847690 2 := atRoot data74 I11.b74x13
def use74 : List (ℕ×ℕ) := [(75760240,2),(8651384,2),(77760919,2),(102335317,2),(103036086,2),(68953724,2),(86873612,2),(76425012,2),(77336276,2),(85203704,2),(84353912,2),(28412059,2),(32022683,2),(28362011,2),(27439387,2),(84973401,2),(85037913,2),(85006185,2),(85038889,2),(85038921,2),(86323386,2),(86843578,2),(84750570,2),(86847658,2),(86847690,2)]
theorem checkTerms74 : Even.tested yy74 use74 := by decide +kernel
theorem parts74 : Roots dd74 yy74 use74 :=
  rpart old74x0 (
   rpart old74x1 (
   rpart old74x5 (
   rpart old74x6 (
   rpart old74x7 (
   rpart old74x8 (
   rpart old74x9 (
   rpart old74x10 (
   rpart old74x11 (
   rpart old74x12 (
   rpart old74x13 (
   rpart cell74x0 (
   rpart cell74x1 (
   rpart cell74x2 (
   rpart cell74x3 (
   rpart cell74x4 (
   rpart cell74x5 (
   rpart cell74x6 (
   rpart cell74x7 (
   rpart cell74x8 (
   rpart cell74x9 (
   rpart cell74x10 (
   rpart cell74x11 (
   rpart cell74x12 (
   rpart cell74x13 (
   rend)))))))))))))))))))))))))
theorem clean74 : Bit11.Avoid hh74 := Bit11.exclude agree74 cover74 (heavy checkTerms74 parts74) (by intro _;decide +kernel)
#print axioms clean74
end Bit11
