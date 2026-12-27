import Cut28x32v6668
import Cut28x33v97
import Cut28x33v101
import Cut28x34v102
import Cut28x34v105
import Cut28x35v111
import Cut28x35v116
import Cut28x36v117
import Cut28x36v120
import Cut28x37v124
import Cut28x37v132
import Cut28x38v136
import Cut28x38v148
import Cut28x39v156
import Cut28x39v175
import Cut28x40v176
import Index119x2
import BookRule28
namespace Mark28
set_option maxHeartbeats 9900000
set_option maxRecDepth 34000
theorem carried6668 : Clear (page leaf6668) := provePage listed6668 solved6668 (by decide +kernel)
theorem clearPage32 : Clear dbPage32 := carried6668
theorem carried97 : Clear (page leaf97) := provePage listed97 solved97 (by decide +kernel)
theorem carried98 : Clear (page leaf98) := provePage listed98 solved98 (by decide +kernel)
theorem carried99 : Clear (page leaf99) := provePage listed99 solved99 (by decide +kernel)
theorem carried100 : Clear (page leaf100) := provePage listed100 solved100 (by decide +kernel)
theorem clearPage33 : Clear dbPage33 := (zipClear (zipClear carried97 carried98) (zipClear carried99 carried100))
theorem carried101 : Clear (page leaf101) := provePage listed101 solved101 (by decide +kernel)
theorem clearPage34 : Clear dbPage34 := carried101
theorem carried102 : Clear (page leaf102) := provePage listed102 solved102 (by decide +kernel)
theorem carried103 : Clear (page leaf103) := provePage listed103 solved103 (by decide +kernel)
theorem carried104 : Clear (page leaf104) := provePage listed104 solved104 (by decide +kernel)
theorem clearPage35 : Clear dbPage35 := (zipClear carried102 (zipClear carried103 carried104))
theorem carried105 : Clear (page leaf105) := provePage listed105 solved105 (by decide +kernel)
theorem carried109 : Clear (page leaf109) := provePage listed109 solved109 (by decide +kernel)
theorem clearPage36 : Clear dbPage36 := (zipClear carried105 carried109)
theorem carried111 : Clear (page leaf111) := provePage listed111 solved111 (by decide +kernel)
theorem carried112 : Clear (page leaf112) := provePage listed112 solved112 (by decide +kernel)
theorem carried113 : Clear (page leaf113) := provePage listed113 solved113 (by decide +kernel)
theorem carried115 : Clear (page leaf115) := provePage listed115 solved115 (by decide +kernel)
theorem clearPage37 : Clear dbPage37 := (zipClear (zipClear carried111 carried112) (zipClear carried113 carried115))
theorem carried116 : Clear (page leaf116) := provePage listed116 solved116 (by decide +kernel)
theorem clearPage38 : Clear dbPage38 := carried116
theorem carried117 : Clear (page leaf117) := provePage listed117 solved117 (by decide +kernel)
theorem carried118 : Clear (page leaf118) := provePage listed118 solved118 (by decide +kernel)
theorem carried119 : Clear (page leaf119) := provePage listed119 solved119 (by decide +kernel)
theorem clearPage39 : Clear dbPage39 := (zipClear carried117 (zipClear carried118 carried119))
theorem carried120 : Clear (page leaf120) := provePage listed120 solved120 (by decide +kernel)
theorem carried122 : Clear (page leaf122) := provePage listed122 solved122 (by decide +kernel)
theorem clearPage40 : Clear dbPage40 := (zipClear carried120 carried122)
theorem carried124 : Clear (page leaf124) := provePage listed124 solved124 (by decide +kernel)
theorem carried126 : Clear (page leaf126) := provePage listed126 solved126 (by decide +kernel)
theorem carried127 : Clear (page leaf127) := provePage listed127 solved127 (by decide +kernel)
theorem carried128 : Clear (page leaf128) := provePage listed128 solved128 (by decide +kernel)
theorem clearPage41 : Clear dbPage41 := (zipClear (zipClear carried124 carried126) (zipClear carried127 carried128))
theorem carried132 : Clear (page leaf132) := provePage listed132 solved132 (by decide +kernel)
theorem clearPage42 : Clear dbPage42 := carried132
theorem carried136 : Clear (page leaf136) := provePage listed136 solved136 (by decide +kernel)
theorem carried139 : Clear (page leaf139) := provePage listed139 solved139 (by decide +kernel)
theorem carried143 : Clear (page leaf143) := provePage listed143 solved143 (by decide +kernel)
theorem clearPage43 : Clear dbPage43 := (zipClear carried136 (zipClear carried139 carried143))
theorem carried148 : Clear (page leaf148) := provePage listed148 solved148 (by decide +kernel)
theorem carried149 : Clear (page leaf149) := provePage listed149 solved149 (by decide +kernel)
theorem clearPage44 : Clear dbPage44 := (zipClear carried148 carried149)
theorem carried156 : Clear (page leaf156) := provePage listed156 solved156 (by decide +kernel)
theorem carried158 : Clear (page leaf158) := provePage listed158 solved158 (by decide +kernel)
theorem carried163 : Clear (page leaf163) := provePage listed163 solved163 (by decide +kernel)
theorem carried174 : Clear (page leaf174) := provePage listed174 solved174 (by decide +kernel)
theorem clearPage45 : Clear dbPage45 := (zipClear (zipClear carried156 carried158) (zipClear carried163 carried174))
theorem carried175 : Clear (page leaf175) := provePage listed175 solved175 (by decide +kernel)
theorem clearPage46 : Clear dbPage46 := carried175
theorem carried176 : Clear (page leaf176) := provePage listed176 solved176 (by decide +kernel)
theorem carried177 : Clear (page leaf177) := provePage listed177 solved177 (by decide +kernel)
theorem carried179 : Clear (page leaf179) := provePage listed179 solved179 (by decide +kernel)
theorem carried184 : Clear (page leaf184) := provePage listed184 solved184 (by decide +kernel)
theorem clearPage47 : Clear dbPage47 := (zipClear (zipClear carried176 carried177) (zipClear carried179 carried184))
theorem clearChapter2 : Clear dbChapter2 := (zipClear (zipClear (zipClear (zipClear clearPage32 clearPage33) (zipClear clearPage34 clearPage35)) (zipClear (zipClear clearPage36 clearPage37) (zipClear clearPage38 clearPage39))) (zipClear (zipClear (zipClear clearPage40 clearPage41) (zipClear clearPage42 clearPage43)) (zipClear (zipClear clearPage44 clearPage45) (zipClear clearPage46 clearPage47))))
#print axioms clearChapter2
end Mark28
