import Cut28x450v402
import Cut28x450v418
import Cut28x450v430
import Cut28x451v431
import Cut28x451v460
import Cut28x452v472
import Cut28x452v496
import Cut28x453v497
import Cut28x453v564
import Cut28x454v577
import Cut28x454v584
import Cut28x455v606
import Cut28x456v712
import Cut28x457v759
import Cut28x457v782
import Cut28x458v796
import Index119x32
import BookRule28
namespace Mark28
set_option maxHeartbeats 9900000
set_option maxRecDepth 34000
theorem carried402 : Clear (page leaf402) := provePage listed402 solved402 (by decide +kernel)
theorem carried413 : Clear (page leaf413) := provePage listed413 solved413 (by decide +kernel)
theorem carried414 : Clear (page leaf414) := provePage listed414 solved414 (by decide +kernel)
theorem clearPage512 : Clear dbPage512 := (zipClear carried402 (zipClear carried413 carried414))
theorem carried418 : Clear (page leaf418) := provePage listed418 solved418 (by decide +kernel)
theorem clearPage513 : Clear dbPage513 := carried418
theorem carried430 : Clear (page leaf430) := provePage listed430 solved430 (by decide +kernel)
theorem clearPage514 : Clear dbPage514 := carried430
theorem carried431 : Clear (page leaf431) := provePage listed431 solved431 (by decide +kernel)
theorem carried443 : Clear (page leaf443) := provePage listed443 solved443 (by decide +kernel)
theorem carried458 : Clear (page leaf458) := provePage listed458 solved458 (by decide +kernel)
theorem clearPage515 : Clear dbPage515 := (zipClear carried431 (zipClear carried443 carried458))
theorem carried460 : Clear (page leaf460) := provePage listed460 solved460 (by decide +kernel)
theorem carried464 : Clear (page leaf464) := provePage listed464 solved464 (by decide +kernel)
theorem clearPage516 : Clear dbPage516 := (zipClear carried460 carried464)
theorem carried472 : Clear (page leaf472) := provePage listed472 solved472 (by decide +kernel)
theorem carried482 : Clear (page leaf482) := provePage listed482 solved482 (by decide +kernel)
theorem carried487 : Clear (page leaf487) := provePage listed487 solved487 (by decide +kernel)
theorem carried490 : Clear (page leaf490) := provePage listed490 solved490 (by decide +kernel)
theorem clearPage517 : Clear dbPage517 := (zipClear (zipClear carried472 carried482) (zipClear carried487 carried490))
theorem carried496 : Clear (page leaf496) := provePage listed496 solved496 (by decide +kernel)
theorem clearPage518 : Clear dbPage518 := carried496
theorem carried497 : Clear (page leaf497) := provePage listed497 solved497 (by decide +kernel)
theorem carried498 : Clear (page leaf498) := provePage listed498 solved498 (by decide +kernel)
theorem carried520 : Clear (page leaf520) := provePage listed520 solved520 (by decide +kernel)
theorem clearPage519 : Clear dbPage519 := (zipClear carried497 (zipClear carried498 carried520))
theorem carried564 : Clear (page leaf564) := provePage listed564 solved564 (by decide +kernel)
theorem carried569 : Clear (page leaf569) := provePage listed569 solved569 (by decide +kernel)
theorem clearPage520 : Clear dbPage520 := (zipClear carried564 carried569)
theorem carried577 : Clear (page leaf577) := provePage listed577 solved577 (by decide +kernel)
theorem carried579 : Clear (page leaf579) := provePage listed579 solved579 (by decide +kernel)
theorem carried580 : Clear (page leaf580) := provePage listed580 solved580 (by decide +kernel)
theorem clearPage521 : Clear dbPage521 := (zipClear carried577 (zipClear carried579 carried580))
theorem carried584 : Clear (page leaf584) := provePage listed584 solved584 (by decide +kernel)
theorem carried600 : Clear (page leaf600) := provePage listed600 solved600 (by decide +kernel)
theorem clearPage522 : Clear dbPage522 := (zipClear carried584 carried600)
theorem carried606 : Clear (page leaf606) := provePage listed606 solved606 (by decide +kernel)
theorem carried615 : Clear (page leaf615) := provePage listed615 solved615 (by decide +kernel)
theorem carried625 : Clear (page leaf625) := provePage listed625 solved625 (by decide +kernel)
theorem carried645 : Clear (page leaf645) := provePage listed645 solved645 (by decide +kernel)
theorem carried647 : Clear (page leaf647) := provePage listed647 solved647 (by decide +kernel)
theorem clearPage523 : Clear dbPage523 := (zipClear (zipClear carried606 carried615) (zipClear carried625 (zipClear carried645 carried647)))
theorem carried712 : Clear (page leaf712) := provePage listed712 solved712 (by decide +kernel)
theorem carried722 : Clear (page leaf722) := provePage listed722 solved722 (by decide +kernel)
theorem carried724 : Clear (page leaf724) := provePage listed724 solved724 (by decide +kernel)
theorem carried729 : Clear (page leaf729) := provePage listed729 solved729 (by decide +kernel)
theorem carried736 : Clear (page leaf736) := provePage listed736 solved736 (by decide +kernel)
theorem clearPage524 : Clear dbPage524 := (zipClear (zipClear carried712 carried722) (zipClear carried724 (zipClear carried729 carried736)))
theorem carried759 : Clear (page leaf759) := provePage listed759 solved759 (by decide +kernel)
theorem carried777 : Clear (page leaf777) := provePage listed777 solved777 (by decide +kernel)
theorem carried781 : Clear (page leaf781) := provePage listed781 solved781 (by decide +kernel)
theorem clearPage525 : Clear dbPage525 := (zipClear carried759 (zipClear carried777 carried781))
theorem carried782 : Clear (page leaf782) := provePage listed782 solved782 (by decide +kernel)
theorem carried793 : Clear (page leaf793) := provePage listed793 solved793 (by decide +kernel)
theorem clearPage526 : Clear dbPage526 := (zipClear carried782 carried793)
theorem carried796 : Clear (page leaf796) := provePage listed796 solved796 (by decide +kernel)
theorem carried798 : Clear (page leaf798) := provePage listed798 solved798 (by decide +kernel)
theorem carried800 : Clear (page leaf800) := provePage listed800 solved800 (by decide +kernel)
theorem carried806 : Clear (page leaf806) := provePage listed806 solved806 (by decide +kernel)
theorem carried810 : Clear (page leaf810) := provePage listed810 solved810 (by decide +kernel)
theorem clearPage527 : Clear dbPage527 := (zipClear (zipClear carried796 carried798) (zipClear carried800 (zipClear carried806 carried810)))
theorem clearChapter32 : Clear dbChapter32 := (zipClear (zipClear (zipClear (zipClear clearPage512 clearPage513) (zipClear clearPage514 clearPage515)) (zipClear (zipClear clearPage516 clearPage517) (zipClear clearPage518 clearPage519))) (zipClear (zipClear (zipClear clearPage520 clearPage521) (zipClear clearPage522 clearPage523)) (zipClear (zipClear clearPage524 clearPage525) (zipClear clearPage526 clearPage527))))
#print axioms clearChapter32
end Mark28
