import CheckHeavy
import ScreenGroup103
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf824 : Proof := (.done [1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,2,1,1,1,2,2,1,1,1,1,2,2,1,2,1,1,1,2,2,2,4,1,1,1,1,4,1,1,1,1,2,1,1,1,4,4,4,4,4,4,4,1,1,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,2,4,1,1,1,1,2,2,1,2,2,4,4,4,4,4,4,4,4,4,1,2,2,1,1,1,1,1,1,1,1,4,2,2,2,2,2,2,4,2,1,1,1,1,1,1,2,1,1,1,1,2,1,1,2])
theorem ok824 : check dd824 yy824 7 pf824 := by decide +kernel
theorem good824 : Passes dd824 yy824 7 := checkSound (by intro z h;simp only [dd824,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf824 ok824
def pf825 : Proof := (.done [1,8,8,2,1,1,1,1,1,1,2,1,1,1,1,1,1,4,8,1,1,1,1,4,4,1,2,8,2,1,1,1,1,1,4,8,1,1,1,1,8,2,4,4,4,8,8,2,1,8,2,1,4,2,2,4,8,8,2,2,2,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,8,4,2,4,4,8,4,2,2,2])
theorem ok825 : check dd825 yy825 7 pf825 := by decide +kernel
theorem good825 : Passes dd825 yy825 7 := checkSound (by intro z h;simp only [dd825,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf825 ok825
def pf826 : Proof := (.done [1,1,2,1,2,2,2,2,1,1,1,4,1,4,2,2,2,4,1,1,8,1,1,1,4,4,2,2,2,8,8,8,8,2,8,8,8,8,8,1,8,1,1,1,2,4,4,2,2,1,2,2,1,2,2,1,2,1,3,1,1,1,2,1,1,1,1,1,2,2,2,2,2,2,2,1,1,1,2,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,2,2,2,2,2,2,2,16,2,1,2,1,1,1,1,1,2,2,2,2,2,2,1,4,1,1,1,2,1,2,8,4,4,2,4,4,4,4,2,2,8,4,4,4,4,4,4,2,2,2,2,1,2,4,1,1,1,16,16,1,1,1,8,8,1,8,2,1,8,8,4,1,4,2,2,8,1,8,2,4,8,8,16,16])
theorem ok826 : check dd826 yy826 7 pf826 := by decide +kernel
theorem good826 : Passes dd826 yy826 7 := checkSound (by intro z h;simp only [dd826,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf826 ok826
def pf827 : Proof := (.done [2,2,2,2,2,2,2,4,2,2,2,2,2,4,1,1,1,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,2,4,4,2,1,1,1,1,1,1,1,1,2,1,1,2,1,2,2,8,4,4,2,2,2,1,4,1,2,2,2,2,2,2,2,4,1,2,2,2,8,2,2,2,2,1,2,8,2,1,2,2,1,4,2,1,8,2,1,2,8,8,2,2,4,4,2,2,4,1,1,2,4,2,8,8,1,4,1,1,2,2,2,4,2,4,2,4,2,8,2,8,8,8,8,8])
theorem ok827 : check dd827 yy827 7 pf827 := by decide +kernel
theorem good827 : Passes dd827 yy827 7 := checkSound (by intro z h;simp only [dd827,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf827 ok827
def pf828 : Proof := (.done [2,8,8,2,8,2,1,2,2,1,1,1,2,1,2,1,1,2,2,1,1,1,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,2,2,2,1,3,1,1,1,1,1,1,1,2,1,1,1,2,8,8,8,2,1,8,2,1,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,2,2,1,1,2,2,2,2,2,4,4,4,4,4,4,4,4,4,4,4,4,4,2,2,4,2,2,2,4,4,2,2,4,2,2,4,1,1,2,2,2,2,2,1,2,1,1,1,1,1,2,2,4,4,4,1,2,4,2,1,4,4,1,8,8,1,8,2,2,2,2,8,8,1,8,1,1,1,2,1,1,1,1,1,1,1,4,1,2,4])
theorem ok828 : check dd828 yy828 7 pf828 := by decide +kernel
theorem good828 : Passes dd828 yy828 7 := checkSound (by intro z h;simp only [dd828,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf828 ok828
def pf829 : Proof := (.done [2,8,2,2,2,2,1,2,2,1,1,1,2,8,2,2,2,2,4,2,2,4,4,1,1,1,1,1,4,4,8,2,1,1,8,1,8,2,8,2,1,4,2,8,2,2,8,8,2,3,1,8,2,2,2,2,2,8,2,8,1,1,2,8,1,2,2,2,2,2,2,2,1,2,2,2,2,8,8,2,8,2,8,8,2,1,1,1,1,1,2,4,2,1,2,2,8,2,2,2,2,2,8,2,8,8,8,2,2,2,2,8,1,1,2,4,4,4,8,4,4,4,4,4,4,4,4,1,1,4,4,4,4,2,2,4,8,8,2,1,4,2,1,8,2,4,8,2,2,4,2])
theorem ok829 : check dd829 yy829 7 pf829 := by decide +kernel
theorem good829 : Passes dd829 yy829 7 := checkSound (by intro z h;simp only [dd829,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf829 ok829
def pf830 : Proof := (.done [4,1,2,2,8,1,1,3,1,8,1,8,1,1,2,8,1,1,1,1,1,1,1,4,4,4,2,2,2,1,4,4,2,2,2,8,8,16,8,2,2,2,2,1,1,1,2,2,2,2,2,2,2,2,2,2,2,8,2,2,2,1,1,2,2,2,2,2,2,2,2,2,2,2,1,1,1,2,2,2,1,8,2,2,2,2,2,2,2,2,1,2,2,2,2,2,4,2,2,1,1,2,8,2,8,8,2,8,1,2,2,2,2,4,4,1,2,1,1,1,1,1,1,1,8,8,8,2,2,1,2,4,2,1,1,1,1,1,1,2,2,2,2,1,1,8,4,8,2,4,2,2,2,1,2,2,2,8,4,4,1,4,1,1,1,1,1,1,1,1,4,1])
theorem ok830 : check dd830 yy830 7 pf830 := by decide +kernel
theorem good830 : Passes dd830 yy830 7 := checkSound (by intro z h;simp only [dd830,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf830 ok830
def pf831 : Proof := (.done [2,2,2,1,1,1,2,2,2,2,2,2,2,4,2,2,1,2,2,1,2,2,4,1,4,4,4,4,4,4,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,2,2,4,4,4,4,2,4,1,1,1,1,1])
theorem ok831 : check dd831 yy831 7 pf831 := by decide +kernel
theorem good831 : Passes dd831 yy831 7 := checkSound (by intro z h;simp only [dd831,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf831 ok831
#print axioms good831
end Quick
