import FamilyLists
import Outreach
import ColorGroup204
import ColorGroup205
import ColorGroup206
import ColorGroup207
import ColorGroup208
import ColorGroup209
import ColorGroup210
import ColorGroup211
namespace Quick
open Fast F5
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000
def co204 : Bins := [src1636,src1637,src1638,src1639,src1640,src1641,src1642,src1643]
theorem done204 : ∀ v ∈ co204, Avoid 12 7 v := by
  intro v m
  simp only [co204,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exclude agree1636 cover1636 good1636
  · exact exclude agree1637 cover1637 good1637
  · exact exclude agree1638 cover1638 good1638
  · exact exclude agree1639 cover1639 good1639
  · exact exclude agree1640 cover1640 good1640
  · exact exclude agree1641 cover1641 good1641
  · exact exclude agree1642 cover1642 good1642
  · exact exclude agree1643 cover1643 good1643
#print axioms done204
def co205 : Bins := [src1644,src1645,src1646,src1647,src1648,src1649,src1650,src1651]
theorem done205 : ∀ v ∈ co205, Avoid 12 7 v := by
  intro v m
  simp only [co205,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exclude agree1644 cover1644 good1644
  · exact exclude agree1645 cover1645 good1645
  · exact exclude agree1646 cover1646 good1646
  · exact exclude agree1647 cover1647 good1647
  · exact exclude agree1648 cover1648 good1648
  · exact exclude agree1649 cover1649 good1649
  · exact exclude agree1650 cover1650 good1650
  · exact exclude agree1651 cover1651 good1651
#print axioms done205
def co206 : Bins := [src1652,src1653,src1654,src1655,src1656,src1657,src1658,src1659]
theorem done206 : ∀ v ∈ co206, Avoid 12 7 v := by
  intro v m
  simp only [co206,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exclude agree1652 cover1652 good1652
  · exact exclude agree1653 cover1653 good1653
  · exact exclude agree1654 cover1654 good1654
  · exact exclude agree1655 cover1655 good1655
  · exact exclude agree1656 cover1656 good1656
  · exact exclude agree1657 cover1657 good1657
  · exact exclude agree1658 cover1658 good1658
  · exact exclude agree1659 cover1659 good1659
#print axioms done206
def co207 : Bins := [src1661,src1662,src1663,src1664,src1665,src1666,src1667,src1668]
theorem done207 : ∀ v ∈ co207, Avoid 12 7 v := by
  intro v m
  simp only [co207,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exclude agree1661 cover1661 good1661
  · exact exclude agree1662 cover1662 good1662
  · exact exclude agree1663 cover1663 good1663
  · exact exclude agree1664 cover1664 good1664
  · exact exclude agree1665 cover1665 good1665
  · exact exclude agree1666 cover1666 good1666
  · exact exclude agree1667 cover1667 good1667
  · exact exclude agree1668 cover1668 good1668
#print axioms done207
def co208 : Bins := [src1669,src1670,src1671,src1672,src1673,src1674,src1675,src1676]
theorem done208 : ∀ v ∈ co208, Avoid 12 7 v := by
  intro v m
  simp only [co208,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exclude agree1669 cover1669 good1669
  · exact exclude agree1670 cover1670 good1670
  · exact exclude agree1671 cover1671 good1671
  · exact exclude agree1672 cover1672 good1672
  · exact exclude agree1673 cover1673 good1673
  · exact exclude agree1674 cover1674 good1674
  · exact exclude agree1675 cover1675 good1675
  · exact exclude agree1676 cover1676 good1676
#print axioms done208
def co209 : Bins := [src1677,src1678,src1679,src1680,src1681,src1682,src1683,src1684]
theorem done209 : ∀ v ∈ co209, Avoid 12 7 v := by
  intro v m
  simp only [co209,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exclude agree1677 cover1677 good1677
  · exact exclude agree1678 cover1678 good1678
  · exact exclude agree1679 cover1679 good1679
  · exact exclude agree1680 cover1680 good1680
  · exact exclude agree1681 cover1681 good1681
  · exact exclude agree1682 cover1682 good1682
  · exact exclude agree1683 cover1683 good1683
  · exact exclude agree1684 cover1684 good1684
#print axioms done209
def co210 : Bins := [src1685,src1686,src1687,src1688,src1689,src1690,src1691,src1692]
theorem done210 : ∀ v ∈ co210, Avoid 12 7 v := by
  intro v m
  simp only [co210,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exclude agree1685 cover1685 good1685
  · exact exclude agree1686 cover1686 good1686
  · exact exclude agree1687 cover1687 good1687
  · exact exclude agree1688 cover1688 good1688
  · exact exclude agree1689 cover1689 good1689
  · exact exclude agree1690 cover1690 good1690
  · exact exclude agree1691 cover1691 good1691
  · exact exclude agree1692 cover1692 good1692
#print axioms done210
def co211 : Bins := [src1693,src1694]
theorem done211 : ∀ v ∈ co211, Avoid 12 7 v := by
  intro v m
  simp only [co211,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact exclude agree1693 cover1693 good1693
  · exact exclude agree1694 cover1694 good1694
#print axioms done211
end Quick
