import Force339
import Joint1662
import Joint1674
import Joint1676
import Joint1678
import Joint1682
import Joint1690
namespace Span
open F5 (Bins)
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
def list1664 : Bins := [Fast.src1670,Fast.src1671,Fast.src1672,Fast.src1673,Fast.src1674,Fast.src1675,Fast.src1676,Fast.src1677,Fast.src1678,Fast.src1679,Fast.src1680,Fast.src1681,Fast.src1682,Fast.src1683,Fast.src1684,Fast.src1685,Fast.src1686,Fast.src1687,Fast.src1688,Fast.src1689,Fast.src1690,Fast.src1691,Fast.src1692,Fast.src1693,Fast.src1694]
theorem done1664 : ∀ v ∈ list1664, Limit 12 5 v := by
  intro v m
  simp only [list1664,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Ribbon.limit1670
  · exact Ribbon.limit1671
  · exact Ribbon.limit1672
  · exact Ribbon.limit1673
  · exact Ribbon.limit1674
  · exact Ribbon.limit1675
  · exact Ribbon.limit1676
  · exact Ribbon.limit1677
  · exact Ribbon.limit1678
  · exact Ribbon.limit1679
  · exact Ribbon.limit1680
  · exact Ribbon.limit1681
  · exact Ribbon.limit1682
  · exact Ribbon.limit1683
  · exact Ribbon.limit1684
  · exact Ribbon.limit1685
  · exact Ribbon.limit1686
  · exact Ribbon.limit1687
  · exact Ribbon.limit1688
  · exact Ribbon.limit1689
  · exact Ribbon.limit1690
  · exact Ribbon.limit1691
  · exact Ribbon.limit1692
  · exact Ribbon.limit1693
  · exact Ribbon.limit1694
#print axioms done1664
end Span
