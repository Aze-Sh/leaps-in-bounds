import Force339
import Joint1600
import Joint1610
import Joint1616
import Joint1617
import Joint1618
import Joint1620
import Joint1622
import Joint1624
import Joint1628
import Joint1629
import Joint1631
import Joint1641
import Joint1643
import Joint1645
import Joint1648
import Joint1649
import Joint1650
import Joint1652
import Joint1654
import Joint1656
import Joint1658
import Joint1662
namespace Span
open F5 (Bins)
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
def list1600 : Bins := [Fast.src1604,Fast.src1605,Fast.src1606,Fast.src1607,Fast.src1608,Fast.src1609,Fast.src1610,Fast.src1611,Fast.src1613,Fast.src1614,Fast.src1615,Fast.src1616,Fast.src1617,Fast.src1618,Fast.src1619,Fast.src1620,Fast.src1621,Fast.src1622,Fast.src1623,Fast.src1624,Fast.src1625,Fast.src1626,Fast.src1627,Fast.src1628,Fast.src1629,Fast.src1630,Fast.src1631,Fast.src1632,Fast.src1633,Fast.src1634,Fast.src1635,Fast.src1636,Fast.src1637,Fast.src1638,Fast.src1639,Fast.src1640,Fast.src1641,Fast.src1642,Fast.src1643,Fast.src1644,Fast.src1645,Fast.src1646,Fast.src1647,Fast.src1648,Fast.src1649,Fast.src1650,Fast.src1651,Fast.src1652,Fast.src1653,Fast.src1654,Fast.src1655,Fast.src1656,Fast.src1657,Fast.src1658,Fast.src1659,Fast.src1661,Fast.src1662,Fast.src1663,Fast.src1664,Fast.src1665,Fast.src1666,Fast.src1667,Fast.src1668,Fast.src1669]
theorem done1600 : ∀ v ∈ list1600, Limit 12 5 v := by
  intro v m
  simp only [list1600,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Ribbon.limit1604
  · exact Ribbon.limit1605
  · exact Ribbon.limit1606
  · exact Ribbon.limit1607
  · exact Ribbon.limit1608
  · exact Ribbon.limit1609
  · exact Ribbon.limit1610
  · exact Ribbon.limit1611
  · exact Ribbon.limit1613
  · exact Ribbon.limit1614
  · exact Ribbon.limit1615
  · exact Ribbon.limit1616
  · exact Ribbon.limit1617
  · exact Ribbon.limit1618
  · exact Ribbon.limit1619
  · exact Ribbon.limit1620
  · exact Ribbon.limit1621
  · exact Ribbon.limit1622
  · exact Ribbon.limit1623
  · exact Ribbon.limit1624
  · exact Ribbon.limit1625
  · exact Ribbon.limit1626
  · exact Ribbon.limit1627
  · exact Ribbon.limit1628
  · exact Ribbon.limit1629
  · exact Ribbon.limit1630
  · exact Ribbon.limit1631
  · exact Ribbon.limit1632
  · exact Ribbon.limit1633
  · exact Ribbon.limit1634
  · exact Ribbon.limit1635
  · exact Ribbon.limit1636
  · exact Ribbon.limit1637
  · exact Ribbon.limit1638
  · exact Ribbon.limit1639
  · exact Ribbon.limit1640
  · exact Ribbon.limit1641
  · exact Ribbon.limit1642
  · exact Ribbon.limit1643
  · exact Ribbon.limit1644
  · exact Ribbon.limit1645
  · exact Ribbon.limit1646
  · exact Ribbon.limit1647
  · exact Ribbon.limit1648
  · exact Ribbon.limit1649
  · exact Ribbon.limit1650
  · exact Ribbon.limit1651
  · exact Ribbon.limit1652
  · exact Ribbon.limit1653
  · exact Ribbon.limit1654
  · exact Ribbon.limit1655
  · exact Ribbon.limit1656
  · exact Ribbon.limit1657
  · exact Ribbon.limit1658
  · exact Ribbon.limit1659
  · exact Ribbon.limit1661
  · exact Ribbon.limit1662
  · exact Ribbon.limit1663
  · exact Ribbon.limit1664
  · exact Ribbon.limit1665
  · exact Ribbon.limit1666
  · exact Ribbon.limit1667
  · exact Ribbon.limit1668
  · exact Ribbon.limit1669
#print axioms done1600
end Span
