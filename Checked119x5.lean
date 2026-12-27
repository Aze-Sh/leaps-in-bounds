import Cut28x57v633
import Cut28x58v637
import Cut28x59v651
import Cut28x59v670
import Cut28x60v683
import Cut28x60v697
import Cut28x61v700
import Cut28x61v721
import Cut28x62v828
import Cut28x62v869
import Cut28x63v1011
import Cut28x63v1019
import Cut28x64v1022
import Cut28x64v1036
import Cut28x65v1046
import Cut28x65v1050
import Index119x5
import BookRule28
namespace Mark28
set_option maxHeartbeats 9900000
set_option maxRecDepth 34000
theorem carried633 : Clear (page leaf633) := provePage listed633 solved633 (by decide +kernel)
theorem carried636 : Clear (page leaf636) := provePage listed636 solved636 (by decide +kernel)
theorem clearPage80 : Clear dbPage80 := (zipClear carried633 carried636)
theorem carried637 : Clear (page leaf637) := provePage listed637 solved637 (by decide +kernel)
theorem carried638 : Clear (page leaf638) := provePage listed638 solved638 (by decide +kernel)
theorem carried641 : Clear (page leaf641) := provePage listed641 solved641 (by decide +kernel)
theorem carried646 : Clear (page leaf646) := provePage listed646 solved646 (by decide +kernel)
theorem carried648 : Clear (page leaf648) := provePage listed648 solved648 (by decide +kernel)
theorem clearPage81 : Clear dbPage81 := (zipClear (zipClear carried637 carried638) (zipClear carried641 (zipClear carried646 carried648)))
theorem carried651 : Clear (page leaf651) := provePage listed651 solved651 (by decide +kernel)
theorem carried660 : Clear (page leaf660) := provePage listed660 solved660 (by decide +kernel)
theorem carried663 : Clear (page leaf663) := provePage listed663 solved663 (by decide +kernel)
theorem clearPage82 : Clear dbPage82 := (zipClear carried651 (zipClear carried660 carried663))
theorem carried670 : Clear (page leaf670) := provePage listed670 solved670 (by decide +kernel)
theorem carried681 : Clear (page leaf681) := provePage listed681 solved681 (by decide +kernel)
theorem clearPage83 : Clear dbPage83 := (zipClear carried670 carried681)
theorem carried683 : Clear (page leaf683) := provePage listed683 solved683 (by decide +kernel)
theorem carried687 : Clear (page leaf687) := provePage listed687 solved687 (by decide +kernel)
theorem carried691 : Clear (page leaf691) := provePage listed691 solved691 (by decide +kernel)
theorem carried692 : Clear (page leaf692) := provePage listed692 solved692 (by decide +kernel)
theorem clearPage84 : Clear dbPage84 := (zipClear (zipClear carried683 carried687) (zipClear carried691 carried692))
theorem carried697 : Clear (page leaf697) := provePage listed697 solved697 (by decide +kernel)
theorem clearPage85 : Clear dbPage85 := carried697
theorem carried700 : Clear (page leaf700) := provePage listed700 solved700 (by decide +kernel)
theorem carried701 : Clear (page leaf701) := provePage listed701 solved701 (by decide +kernel)
theorem carried710 : Clear (page leaf710) := provePage listed710 solved710 (by decide +kernel)
theorem carried711 : Clear (page leaf711) := provePage listed711 solved711 (by decide +kernel)
theorem clearPage86 : Clear dbPage86 := (zipClear (zipClear carried700 carried701) (zipClear carried710 carried711))
theorem carried721 : Clear (page leaf721) := provePage listed721 solved721 (by decide +kernel)
theorem clearPage87 : Clear dbPage87 := carried721
theorem carried828 : Clear (page leaf828) := provePage listed828 solved828 (by decide +kernel)
theorem carried831 : Clear (page leaf831) := provePage listed831 solved831 (by decide +kernel)
theorem clearPage88 : Clear dbPage88 := (zipClear carried828 carried831)
theorem carried869 : Clear (page leaf869) := provePage listed869 solved869 (by decide +kernel)
theorem carried901 : Clear (page leaf901) := provePage listed901 solved901 (by decide +kernel)
theorem carried1009 : Clear (page leaf1009) := provePage listed1009 solved1009 (by decide +kernel)
theorem clearPage89 : Clear dbPage89 := (zipClear carried869 (zipClear carried901 carried1009))
theorem carried1011 : Clear (page leaf1011) := provePage listed1011 solved1011 (by decide +kernel)
theorem carried1016 : Clear (page leaf1016) := provePage listed1016 solved1016 (by decide +kernel)
theorem carried1017 : Clear (page leaf1017) := provePage listed1017 solved1017 (by decide +kernel)
theorem clearPage90 : Clear dbPage90 := (zipClear carried1011 (zipClear carried1016 carried1017))
theorem carried1019 : Clear (page leaf1019) := provePage listed1019 solved1019 (by decide +kernel)
theorem carried1020 : Clear (page leaf1020) := provePage listed1020 solved1020 (by decide +kernel)
theorem clearPage91 : Clear dbPage91 := (zipClear carried1019 carried1020)
theorem carried1022 : Clear (page leaf1022) := provePage listed1022 solved1022 (by decide +kernel)
theorem carried1023 : Clear (page leaf1023) := provePage listed1023 solved1023 (by decide +kernel)
theorem carried1030 : Clear (page leaf1030) := provePage listed1030 solved1030 (by decide +kernel)
theorem clearPage92 : Clear dbPage92 := (zipClear carried1022 (zipClear carried1023 carried1030))
theorem carried1036 : Clear (page leaf1036) := provePage listed1036 solved1036 (by decide +kernel)
theorem carried1038 : Clear (page leaf1038) := provePage listed1038 solved1038 (by decide +kernel)
theorem clearPage93 : Clear dbPage93 := (zipClear carried1036 carried1038)
theorem carried1046 : Clear (page leaf1046) := provePage listed1046 solved1046 (by decide +kernel)
theorem carried1048 : Clear (page leaf1048) := provePage listed1048 solved1048 (by decide +kernel)
theorem carried1049 : Clear (page leaf1049) := provePage listed1049 solved1049 (by decide +kernel)
theorem clearPage94 : Clear dbPage94 := (zipClear carried1046 (zipClear carried1048 carried1049))
theorem carried1050 : Clear (page leaf1050) := provePage listed1050 solved1050 (by decide +kernel)
theorem carried1061 : Clear (page leaf1061) := provePage listed1061 solved1061 (by decide +kernel)
theorem clearPage95 : Clear dbPage95 := (zipClear carried1050 carried1061)
theorem clearChapter5 : Clear dbChapter5 := (zipClear (zipClear (zipClear (zipClear clearPage80 clearPage81) (zipClear clearPage82 clearPage83)) (zipClear (zipClear clearPage84 clearPage85) (zipClear clearPage86 clearPage87))) (zipClear (zipClear (zipClear clearPage88 clearPage89) (zipClear clearPage90 clearPage91)) (zipClear (zipClear clearPage92 clearPage93) (zipClear clearPage94 clearPage95))))
#print axioms clearChapter5
end Mark28
