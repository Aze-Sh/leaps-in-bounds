import Cut28x40v188
import Cut28x41v205
import Cut28x41v324
import Cut28x42v325
import Cut28x42v334
import Cut28x43v340
import Cut28x43v344
import Cut28x43v345
import Cut28x44v347
import Cut28x44v363
import Cut28x45v369
import Cut28x46v384
import Cut28x46v389
import Cut28x47v409
import Cut28x47v429
import Cut28x48v436
import Index119x3
import BookRule28
namespace Mark28
set_option maxHeartbeats 9900000
set_option maxRecDepth 34000
theorem carried188 : Clear (page leaf188) := provePage listed188 solved188 (by decide +kernel)
theorem clearPage48 : Clear dbPage48 := carried188
theorem carried205 : Clear (page leaf205) := provePage listed205 solved205 (by decide +kernel)
theorem carried207 : Clear (page leaf207) := provePage listed207 solved207 (by decide +kernel)
theorem carried210 : Clear (page leaf210) := provePage listed210 solved210 (by decide +kernel)
theorem carried323 : Clear (page leaf323) := provePage listed323 solved323 (by decide +kernel)
theorem clearPage49 : Clear dbPage49 := (zipClear (zipClear carried205 carried207) (zipClear carried210 carried323))
theorem carried324 : Clear (page leaf324) := provePage listed324 solved324 (by decide +kernel)
theorem clearPage50 : Clear dbPage50 := carried324
theorem carried325 : Clear (page leaf325) := provePage listed325 solved325 (by decide +kernel)
theorem carried327 : Clear (page leaf327) := provePage listed327 solved327 (by decide +kernel)
theorem carried328 : Clear (page leaf328) := provePage listed328 solved328 (by decide +kernel)
theorem carried333 : Clear (page leaf333) := provePage listed333 solved333 (by decide +kernel)
theorem clearPage51 : Clear dbPage51 := (zipClear (zipClear carried325 carried327) (zipClear carried328 carried333))
theorem carried334 : Clear (page leaf334) := provePage listed334 solved334 (by decide +kernel)
theorem clearPage52 : Clear dbPage52 := carried334
theorem carried340 : Clear (page leaf340) := provePage listed340 solved340 (by decide +kernel)
theorem carried343 : Clear (page leaf343) := provePage listed343 solved343 (by decide +kernel)
theorem clearPage53 : Clear dbPage53 := (zipClear carried340 carried343)
theorem carried344 : Clear (page leaf344) := provePage listed344 solved344 (by decide +kernel)
theorem clearPage54 : Clear dbPage54 := carried344
theorem carried345 : Clear (page leaf345) := provePage listed345 solved345 (by decide +kernel)
theorem carried346 : Clear (page leaf346) := provePage listed346 solved346 (by decide +kernel)
theorem clearPage55 : Clear dbPage55 := (zipClear carried345 carried346)
theorem carried347 : Clear (page leaf347) := provePage listed347 solved347 (by decide +kernel)
theorem carried352 : Clear (page leaf352) := provePage listed352 solved352 (by decide +kernel)
theorem carried353 : Clear (page leaf353) := provePage listed353 solved353 (by decide +kernel)
theorem clearPage56 : Clear dbPage56 := (zipClear carried347 (zipClear carried352 carried353))
theorem carried363 : Clear (page leaf363) := provePage listed363 solved363 (by decide +kernel)
theorem carried366 : Clear (page leaf366) := provePage listed366 solved366 (by decide +kernel)
theorem clearPage57 : Clear dbPage57 := (zipClear carried363 carried366)
theorem carried369 : Clear (page leaf369) := provePage listed369 solved369 (by decide +kernel)
theorem carried372 : Clear (page leaf372) := provePage listed372 solved372 (by decide +kernel)
theorem carried373 : Clear (page leaf373) := provePage listed373 solved373 (by decide +kernel)
theorem carried379 : Clear (page leaf379) := provePage listed379 solved379 (by decide +kernel)
theorem carried382 : Clear (page leaf382) := provePage listed382 solved382 (by decide +kernel)
theorem clearPage58 : Clear dbPage58 := (zipClear (zipClear carried369 carried372) (zipClear carried373 (zipClear carried379 carried382)))
theorem carried384 : Clear (page leaf384) := provePage listed384 solved384 (by decide +kernel)
theorem carried385 : Clear (page leaf385) := provePage listed385 solved385 (by decide +kernel)
theorem carried388 : Clear (page leaf388) := provePage listed388 solved388 (by decide +kernel)
theorem clearPage59 : Clear dbPage59 := (zipClear carried384 (zipClear carried385 carried388))
theorem carried389 : Clear (page leaf389) := provePage listed389 solved389 (by decide +kernel)
theorem carried407 : Clear (page leaf407) := provePage listed407 solved407 (by decide +kernel)
theorem clearPage60 : Clear dbPage60 := (zipClear carried389 carried407)
theorem carried409 : Clear (page leaf409) := provePage listed409 solved409 (by decide +kernel)
theorem carried424 : Clear (page leaf424) := provePage listed424 solved424 (by decide +kernel)
theorem carried428 : Clear (page leaf428) := provePage listed428 solved428 (by decide +kernel)
theorem clearPage61 : Clear dbPage61 := (zipClear carried409 (zipClear carried424 carried428))
theorem carried429 : Clear (page leaf429) := provePage listed429 solved429 (by decide +kernel)
theorem carried432 : Clear (page leaf432) := provePage listed432 solved432 (by decide +kernel)
theorem clearPage62 : Clear dbPage62 := (zipClear carried429 carried432)
theorem carried436 : Clear (page leaf436) := provePage listed436 solved436 (by decide +kernel)
theorem carried437 : Clear (page leaf437) := provePage listed437 solved437 (by decide +kernel)
theorem carried444 : Clear (page leaf444) := provePage listed444 solved444 (by decide +kernel)
theorem clearPage63 : Clear dbPage63 := (zipClear carried436 (zipClear carried437 carried444))
theorem clearChapter3 : Clear dbChapter3 := (zipClear (zipClear (zipClear (zipClear clearPage48 clearPage49) (zipClear clearPage50 clearPage51)) (zipClear (zipClear clearPage52 clearPage53) (zipClear clearPage54 clearPage55))) (zipClear (zipClear (zipClear clearPage56 clearPage57) (zipClear clearPage58 clearPage59)) (zipClear (zipClear clearPage60 clearPage61) (zipClear clearPage62 clearPage63))))
#print axioms clearChapter3
end Mark28
