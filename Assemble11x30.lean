import Combine11
import GroupEven30
import I11N30
import GroupEven31
import I11N31
import GroupEven32
import I11N32
import GroupEven33
import I11N33
import GroupEven34
import I11N34
open Even G28
namespace Bit11
set_option maxRecDepth 105000
set_option maxHeartbeats 140000000
theorem data30 : Source dd30 yy30 1188 I11.p30 I11.g30 := sourceOk I11.in30
theorem cell30x0 : Safe dd30 yy30 8773989 1 := atRoot data30 I11.b30x0
theorem cell30x1 : Safe dd30 yy30 52056424 1 := atRoot data30 I11.b30x1
theorem cell30x2 : Safe dd30 yy30 51499116 1 := atRoot data30 I11.b30x2
theorem cell30x3 : Safe dd30 yy30 51466604 1 := atRoot data30 I11.b30x3
theorem cell30x4 : Safe dd30 yy30 69544207 1 := atRoot data30 I11.b30x4
theorem cell30x5 : Safe dd30 yy30 69217071 1 := atRoot data30 I11.b30x5
theorem cell30x6 : Safe dd30 yy30 13395043 1 := atRoot data30 I11.b30x6
theorem cell30x7 : Safe dd30 yy30 77930891 1 := atRoot data30 I11.b30x7
theorem cell30x8 : Safe dd30 yy30 26628706 1 := atRoot data30 I11.b30x8
theorem cell30x9 : Safe dd30 yy30 26503363 1 := atRoot data30 I11.b30x9
theorem cell30x10 : Safe dd30 yy30 43189097 1 := atRoot data30 I11.b30x10
theorem cell30x11 : Safe dd30 yy30 53756237 1 := atRoot data30 I11.b30x11
theorem cell30x12 : Safe dd30 yy30 54264141 1 := atRoot data30 I11.b30x12
theorem cell30x13 : Safe dd30 yy30 26304972 1 := atRoot data30 I11.b30x13
theorem cell30x14 : Safe dd30 yy30 45171148 1 := atRoot data30 I11.b30x14
theorem cell30x15 : Safe dd30 yy30 9265485 1 := atRoot data30 I11.b30x15
theorem cell30x16 : Safe dd30 yy30 54280269 1 := atRoot data30 I11.b30x16
theorem parts30 : fall dd30 yy30 I11.p30 I11.r30 :=
  fpart (x:=550) cell30x0 (
   fpart (x:=1166) cell30x1 (
   fpart (x:=1093) cell30x2 (
   fpart (x:=1090) cell30x3 (
   fpart (x:=39) cell30x4 (
   fpart (x:=15) cell30x5 (
   fpart (x:=253) cell30x6 (
   fpart (x:=215) cell30x7 (
   fpart (x:=1066) cell30x8 (
   fpart (x:=272) cell30x9 (
   fpart (x:=627) cell30x10 (
   fpart (x:=446) cell30x11 (
   fpart (x:=448) cell30x12 (
   fpart (x:=1106) cell30x13 (
   fpart (x:=1108) cell30x14 (
   fpart (x:=417) cell30x15 (
   fpart (x:=463) cell30x16 (
   fend)))))))))))))))))
theorem clean30 : Bit11.Avoid hh30 := Bit11.exclude agree30 cover30 (residue data30 I11.rb30 parts30) (by decide)
#print axioms clean30
theorem data31 : Source dd31 yy31 668 I11.p31 I11.g31 := sourceOk I11.in31
theorem parts31 : fall dd31 yy31 I11.p31 I11.r31 :=
  fend
theorem clean31 : Bit11.Avoid hh31 := Bit11.exclude agree31 cover31 (residue data31 I11.rb31 parts31) (by decide)
#print axioms clean31
theorem data32 : Source dd32 yy32 1111 I11.p32 I11.g32 := sourceOk I11.in32
theorem cell32x0 : Safe dd32 yy32 25290019 1 := atRoot data32 I11.b32x0
theorem parts32 : fall dd32 yy32 I11.p32 I11.r32 :=
  fpart (x:=526) cell32x0 (
   fend)
theorem clean32 : Bit11.Avoid hh32 := Bit11.exclude agree32 cover32 (residue data32 I11.rb32 parts32) (by decide)
#print axioms clean32
theorem data33 : Source dd33 yy33 935 I11.p33 I11.g33 := sourceOk I11.in33
theorem cell33x0 : Safe dd33 yy33 28625164 1 := atRoot data33 I11.b33x0
theorem cell33x1 : Safe dd33 yy33 84068166 1 := atRoot data33 I11.b33x1
theorem cell33x2 : Safe dd33 yy33 25368824 1 := atRoot data33 I11.b33x2
theorem parts33 : fall dd33 yy33 I11.p33 I11.r33 :=
  fpart (x:=720) cell33x0 (
   fpart (x:=434) cell33x1 (
   fpart (x:=807) cell33x2 (
   fend)))
theorem clean33 : Bit11.Avoid hh33 := Bit11.exclude agree33 cover33 (residue data33 I11.rb33 parts33) (by decide)
#print axioms clean33
theorem data34 : Source dd34 yy34 1354 I11.p34 I11.g34 := sourceOk I11.in34
theorem cell34x0 : Safe dd34 yy34 972340 1 := atRoot data34 I11.b34x0
theorem cell34x1 : Safe dd34 yy34 28058466 1 := atRoot data34 I11.b34x1
theorem cell34x2 : Safe dd34 yy34 6468181 1 := atRoot data34 I11.b34x2
theorem parts34 : fall dd34 yy34 I11.p34 I11.r34 :=
  fpart (x:=1111) cell34x0 (
   fpart (x:=957) cell34x1 (
   fpart (x:=277) cell34x2 (
   fend)))
theorem clean34 : Bit11.Avoid hh34 := Bit11.exclude agree34 cover34 (residue data34 I11.rb34 parts34) (by decide)
#print axioms clean34
end Bit11
