import Cut28x48v446
import Cut28x49v478
import Cut28x49v484
import Cut28x50v486
import Cut28x50v492
import Cut28x51v516
import Cut28x51v518
import Cut28x52v522
import Cut28x53v548
import Cut28x53v557
import Cut28x54v559
import Cut28x54v572
import Cut28x55v586
import Cut28x56v602
import Cut28x56v628
import Cut28x57v629
import Index119x4
import BookRule28
namespace Mark28
set_option maxHeartbeats 9900000
set_option maxRecDepth 34000
theorem carried446 : Clear (page leaf446) := provePage listed446 solved446 (by decide +kernel)
theorem carried476 : Clear (page leaf476) := provePage listed476 solved476 (by decide +kernel)
theorem clearPage64 : Clear dbPage64 := (zipClear carried446 carried476)
theorem carried478 : Clear (page leaf478) := provePage listed478 solved478 (by decide +kernel)
theorem carried479 : Clear (page leaf479) := provePage listed479 solved479 (by decide +kernel)
theorem carried480 : Clear (page leaf480) := provePage listed480 solved480 (by decide +kernel)
theorem carried481 : Clear (page leaf481) := provePage listed481 solved481 (by decide +kernel)
theorem clearPage65 : Clear dbPage65 := (zipClear (zipClear carried478 carried479) (zipClear carried480 carried481))
theorem carried484 : Clear (page leaf484) := provePage listed484 solved484 (by decide +kernel)
theorem clearPage66 : Clear dbPage66 := carried484
theorem carried486 : Clear (page leaf486) := provePage listed486 solved486 (by decide +kernel)
theorem carried489 : Clear (page leaf489) := provePage listed489 solved489 (by decide +kernel)
theorem carried491 : Clear (page leaf491) := provePage listed491 solved491 (by decide +kernel)
theorem clearPage67 : Clear dbPage67 := (zipClear carried486 (zipClear carried489 carried491))
theorem carried492 : Clear (page leaf492) := provePage listed492 solved492 (by decide +kernel)
theorem carried505 : Clear (page leaf505) := provePage listed505 solved505 (by decide +kernel)
theorem clearPage68 : Clear dbPage68 := (zipClear carried492 carried505)
theorem carried516 : Clear (page leaf516) := provePage listed516 solved516 (by decide +kernel)
theorem carried517 : Clear (page leaf517) := provePage listed517 solved517 (by decide +kernel)
theorem clearPage69 : Clear dbPage69 := (zipClear carried516 carried517)
theorem carried518 : Clear (page leaf518) := provePage listed518 solved518 (by decide +kernel)
theorem carried519 : Clear (page leaf519) := provePage listed519 solved519 (by decide +kernel)
theorem carried521 : Clear (page leaf521) := provePage listed521 solved521 (by decide +kernel)
theorem clearPage70 : Clear dbPage70 := (zipClear carried518 (zipClear carried519 carried521))
theorem carried522 : Clear (page leaf522) := provePage listed522 solved522 (by decide +kernel)
theorem carried532 : Clear (page leaf532) := provePage listed532 solved532 (by decide +kernel)
theorem carried533 : Clear (page leaf533) := provePage listed533 solved533 (by decide +kernel)
theorem carried535 : Clear (page leaf535) := provePage listed535 solved535 (by decide +kernel)
theorem carried542 : Clear (page leaf542) := provePage listed542 solved542 (by decide +kernel)
theorem clearPage71 : Clear dbPage71 := (zipClear (zipClear carried522 carried532) (zipClear carried533 (zipClear carried535 carried542)))
theorem carried548 : Clear (page leaf548) := provePage listed548 solved548 (by decide +kernel)
theorem carried550 : Clear (page leaf550) := provePage listed550 solved550 (by decide +kernel)
theorem carried552 : Clear (page leaf552) := provePage listed552 solved552 (by decide +kernel)
theorem carried553 : Clear (page leaf553) := provePage listed553 solved553 (by decide +kernel)
theorem clearPage72 : Clear dbPage72 := (zipClear (zipClear carried548 carried550) (zipClear carried552 carried553))
theorem carried557 : Clear (page leaf557) := provePage listed557 solved557 (by decide +kernel)
theorem clearPage73 : Clear dbPage73 := carried557
theorem carried559 : Clear (page leaf559) := provePage listed559 solved559 (by decide +kernel)
theorem carried560 : Clear (page leaf560) := provePage listed560 solved560 (by decide +kernel)
theorem carried561 : Clear (page leaf561) := provePage listed561 solved561 (by decide +kernel)
theorem carried570 : Clear (page leaf570) := provePage listed570 solved570 (by decide +kernel)
theorem clearPage74 : Clear dbPage74 := (zipClear (zipClear carried559 carried560) (zipClear carried561 carried570))
theorem carried572 : Clear (page leaf572) := provePage listed572 solved572 (by decide +kernel)
theorem clearPage75 : Clear dbPage75 := carried572
theorem carried586 : Clear (page leaf586) := provePage listed586 solved586 (by decide +kernel)
theorem carried588 : Clear (page leaf588) := provePage listed588 solved588 (by decide +kernel)
theorem carried590 : Clear (page leaf590) := provePage listed590 solved590 (by decide +kernel)
theorem carried597 : Clear (page leaf597) := provePage listed597 solved597 (by decide +kernel)
theorem carried599 : Clear (page leaf599) := provePage listed599 solved599 (by decide +kernel)
theorem clearPage76 : Clear dbPage76 := (zipClear (zipClear carried586 carried588) (zipClear carried590 (zipClear carried597 carried599)))
theorem carried602 : Clear (page leaf602) := provePage listed602 solved602 (by decide +kernel)
theorem carried605 : Clear (page leaf605) := provePage listed605 solved605 (by decide +kernel)
theorem carried614 : Clear (page leaf614) := provePage listed614 solved614 (by decide +kernel)
theorem carried616 : Clear (page leaf616) := provePage listed616 solved616 (by decide +kernel)
theorem clearPage77 : Clear dbPage77 := (zipClear (zipClear carried602 carried605) (zipClear carried614 carried616))
theorem carried628 : Clear (page leaf628) := provePage listed628 solved628 (by decide +kernel)
theorem clearPage78 : Clear dbPage78 := carried628
theorem carried629 : Clear (page leaf629) := provePage listed629 solved629 (by decide +kernel)
theorem carried630 : Clear (page leaf630) := provePage listed630 solved630 (by decide +kernel)
theorem carried631 : Clear (page leaf631) := provePage listed631 solved631 (by decide +kernel)
theorem clearPage79 : Clear dbPage79 := (zipClear carried629 (zipClear carried630 carried631))
theorem clearChapter4 : Clear dbChapter4 := (zipClear (zipClear (zipClear (zipClear clearPage64 clearPage65) (zipClear clearPage66 clearPage67)) (zipClear (zipClear clearPage68 clearPage69) (zipClear clearPage70 clearPage71))) (zipClear (zipClear (zipClear clearPage72 clearPage73) (zipClear clearPage74 clearPage75)) (zipClear (zipClear clearPage76 clearPage77) (zipClear clearPage78 clearPage79))))
#print axioms clearChapter4
end Mark28
