import Cut28x631v6104
import Cut28x631v6149
import Cut28x632v6204
import Cut28x633v6232
import Cut28x634v6299
import Cut28x635v6363
import Cut28x636v6483
import Cut28x636v6502
import Cut28x637v6514
import Cut28x637v6562
import Cut28x638v6563
import Cut28x638v6656
import Index119x49
import BookRule28
namespace Mark28
set_option maxHeartbeats 9900000
set_option maxRecDepth 34000
theorem carried6104 : Clear (page leaf6104) := provePage listed6104 solved6104 (by decide +kernel)
theorem carried6136 : Clear (page leaf6136) := provePage listed6136 solved6136 (by decide +kernel)
theorem carried6148 : Clear (page leaf6148) := provePage listed6148 solved6148 (by decide +kernel)
theorem clearPage784 : Clear dbPage784 := (zipClear carried6104 (zipClear carried6136 carried6148))
theorem carried6149 : Clear (page leaf6149) := provePage listed6149 solved6149 (by decide +kernel)
theorem carried6168 : Clear (page leaf6168) := provePage listed6168 solved6168 (by decide +kernel)
theorem clearPage785 : Clear dbPage785 := (zipClear carried6149 carried6168)
theorem carried6204 : Clear (page leaf6204) := provePage listed6204 solved6204 (by decide +kernel)
theorem carried6205 : Clear (page leaf6205) := provePage listed6205 solved6205 (by decide +kernel)
theorem carried6216 : Clear (page leaf6216) := provePage listed6216 solved6216 (by decide +kernel)
theorem carried6221 : Clear (page leaf6221) := provePage listed6221 solved6221 (by decide +kernel)
theorem carried6231 : Clear (page leaf6231) := provePage listed6231 solved6231 (by decide +kernel)
theorem clearPage786 : Clear dbPage786 := (zipClear (zipClear carried6204 carried6205) (zipClear carried6216 (zipClear carried6221 carried6231)))
theorem carried6232 : Clear (page leaf6232) := provePage listed6232 solved6232 (by decide +kernel)
theorem carried6238 : Clear (page leaf6238) := provePage listed6238 solved6238 (by decide +kernel)
theorem carried6249 : Clear (page leaf6249) := provePage listed6249 solved6249 (by decide +kernel)
theorem carried6278 : Clear (page leaf6278) := provePage listed6278 solved6278 (by decide +kernel)
theorem carried6295 : Clear (page leaf6295) := provePage listed6295 solved6295 (by decide +kernel)
theorem clearPage787 : Clear dbPage787 := (zipClear (zipClear carried6232 carried6238) (zipClear carried6249 (zipClear carried6278 carried6295)))
theorem carried6299 : Clear (page leaf6299) := provePage listed6299 solved6299 (by decide +kernel)
theorem carried6306 : Clear (page leaf6306) := provePage listed6306 solved6306 (by decide +kernel)
theorem carried6307 : Clear (page leaf6307) := provePage listed6307 solved6307 (by decide +kernel)
theorem carried6313 : Clear (page leaf6313) := provePage listed6313 solved6313 (by decide +kernel)
theorem carried6357 : Clear (page leaf6357) := provePage listed6357 solved6357 (by decide +kernel)
theorem clearPage788 : Clear dbPage788 := (zipClear (zipClear carried6299 carried6306) (zipClear carried6307 (zipClear carried6313 carried6357)))
theorem carried6363 : Clear (page leaf6363) := provePage listed6363 solved6363 (by decide +kernel)
theorem carried6398 : Clear (page leaf6398) := provePage listed6398 solved6398 (by decide +kernel)
theorem carried6400 : Clear (page leaf6400) := provePage listed6400 solved6400 (by decide +kernel)
theorem carried6453 : Clear (page leaf6453) := provePage listed6453 solved6453 (by decide +kernel)
theorem carried6472 : Clear (page leaf6472) := provePage listed6472 solved6472 (by decide +kernel)
theorem clearPage789 : Clear dbPage789 := (zipClear (zipClear carried6363 carried6398) (zipClear carried6400 (zipClear carried6453 carried6472)))
theorem carried6483 : Clear (page leaf6483) := provePage listed6483 solved6483 (by decide +kernel)
theorem carried6484 : Clear (page leaf6484) := provePage listed6484 solved6484 (by decide +kernel)
theorem carried6490 : Clear (page leaf6490) := provePage listed6490 solved6490 (by decide +kernel)
theorem carried6497 : Clear (page leaf6497) := provePage listed6497 solved6497 (by decide +kernel)
theorem clearPage790 : Clear dbPage790 := (zipClear (zipClear carried6483 carried6484) (zipClear carried6490 carried6497))
theorem carried6502 : Clear (page leaf6502) := provePage listed6502 solved6502 (by decide +kernel)
theorem clearPage791 : Clear dbPage791 := carried6502
theorem carried6514 : Clear (page leaf6514) := provePage listed6514 solved6514 (by decide +kernel)
theorem carried6537 : Clear (page leaf6537) := provePage listed6537 solved6537 (by decide +kernel)
theorem carried6540 : Clear (page leaf6540) := provePage listed6540 solved6540 (by decide +kernel)
theorem carried6559 : Clear (page leaf6559) := provePage listed6559 solved6559 (by decide +kernel)
theorem clearPage792 : Clear dbPage792 := (zipClear (zipClear carried6514 carried6537) (zipClear carried6540 carried6559))
theorem carried6562 : Clear (page leaf6562) := provePage listed6562 solved6562 (by decide +kernel)
theorem clearPage793 : Clear dbPage793 := carried6562
theorem carried6563 : Clear (page leaf6563) := provePage listed6563 solved6563 (by decide +kernel)
theorem carried6565 : Clear (page leaf6565) := provePage listed6565 solved6565 (by decide +kernel)
theorem carried6639 : Clear (page leaf6639) := provePage listed6639 solved6639 (by decide +kernel)
theorem clearPage794 : Clear dbPage794 := (zipClear carried6563 (zipClear carried6565 carried6639))
theorem carried6656 : Clear (page leaf6656) := provePage listed6656 solved6656 (by decide +kernel)
theorem clearPage795 : Clear dbPage795 := carried6656
theorem clearChapter49 : Clear dbChapter49 := (zipClear (zipClear (zipClear clearPage784 (zipClear clearPage785 clearPage786)) (zipClear clearPage787 (zipClear clearPage788 clearPage789))) (zipClear (zipClear clearPage790 (zipClear clearPage791 clearPage792)) (zipClear clearPage793 (zipClear clearPage794 clearPage795))))
#print axioms clearChapter49
end Mark28
