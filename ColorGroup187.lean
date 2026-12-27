import CheckHeavy
import ScreenGroup187
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf1499 : Proof := (.done [8,4,8,8,8,4,4,4,8,8,4,8,8,8,4,4,4,4,8,8,4,4,4,2,2,4,2,2,4,4,4,4,8,8,8,8,8,4,2,4,8,8,8,8,4,2,4,4,4,8,8,8,8,8,8,8,1,3,1,1,1,1,1,1,1,1,1,1,1,1])
theorem ok1499 : check dd1499 yy1499 7 pf1499 := by decide +kernel
theorem good1499 : Passes dd1499 yy1499 7 := checkSound (by intro z h;simp only [dd1499,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf1499 ok1499
def pf1500 : Proof := (.done [1,2,3,2,1,1,1,1,2,1,2,2,2,2,1,1,1,2])
theorem ok1500 : check dd1500 yy1500 7 pf1500 := by decide +kernel
theorem good1500 : Passes dd1500 yy1500 7 := checkSound (by intro z h;simp only [dd1500,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf1500 ok1500
def pf1501 : Proof := (.done [1,1,1,8,8,8,1,1,8,8,8,1,1,2,2,2,2,2,32,2,1,4,8,16,32,2,8,8,1,8,8,1,8,2,2,32,1,2,2,2,1,8,8,8,16,16,8,8,8,4,4,2,1,1,2,2,1,1,2,16,2,32,8,8,16,2,2,1,32,1,1,8,8,1,4,4,8,4,16,4,8,8,8,8,8,8,8,4,2,32,32,4,8,4,16,8,1,16,16,4,8,8,8,4,4,8,4,1,8,32,2,2,2,2,4,4,4,4,2,2,4,4,2,16,32,1,4,4,8,4,4,4,4,4,4,4,4,16,16,2,16,2,8,8,8,8,8,8,2,2,2,2,2,2,16,16,2,1,2,2,1,2,1,8,1,4,1,4,8,8,8,8,8,16,16,2,1,16,4,1,8,4,2,4,1])
theorem ok1501 : check dd1501 yy1501 7 pf1501 := by decide +kernel
theorem good1501 : Passes dd1501 yy1501 7 := checkSound (by intro z h;simp only [dd1501,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf1501 ok1501
def pf1502 : Proof := (.done [4,16,16,8,16,2,2,4,2,2,2,2,16,8,4,4,4,8,2,8,8,2,2,4,2,2,1,1,2,2,8,2,8,1,16,1,2,16,4,8,1,4,4,1,4,4,1,4,2,8,1,1,8,1,8,8,8,1,1,8,8,8,4,1,4,4,1,1,1,1,4,2,2,8,1,1,1,8,4,4,1,1,4,1,8,4,1,2,2,2,2,2,2,2,4,2,4,4,4,2,8,4,2,2,2,4,4,4,8,2,1,4,2,1,1,1,1,1,1,2,2,2,8,1,4,1,4,4,4,4,4,1,1,2,8,4,1,1])
theorem ok1502 : check dd1502 yy1502 7 pf1502 := by decide +kernel
theorem good1502 : Passes dd1502 yy1502 7 := checkSound (by intro z h;simp only [dd1502,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf1502 ok1502
def pf1503 : Proof := (.done [2,8,8,4,4,8,4,4,8,1,1,1,4,8,4,2,2,8,4,2,2,8,8,2,8,8,4,4,1,1,8,4,8,2,2,4,16,4,2,2,2,4,4,4,16,4,4,4,4,4,4,2,2,16,16,2,16,2,2,2,2,2,16,16,4,4,16,8,4,4,8,1,16,16,2,2,4,1,1,1,1,1,4,1,1,2,1,1,1,1,4,4,4,4,4,1,1,1,4,1,1,4,1,4,1,1,1,2,1,4,2,16,1])
theorem ok1503 : check dd1503 yy1503 7 pf1503 := by decide +kernel
theorem good1503 : Passes dd1503 yy1503 7 := checkSound (by intro z h;simp only [dd1503,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf1503 ok1503
def pf1504 : Proof := (.done [2,1,2,4,1,2,2,2,1,1,2,2,2,1,1,4,2,2,2,2,1,4,4,4,1,1,2,2,1,1,1,1,2,2,2,4,4,4,4,4,2,2,1,4,4,4,1,4,4,4,2,1,2,2,2,2,2,2,4,4,4,4,4,4,4,2,2,4,2,4,1,4,1,4,1,2,2,2,1,1,4,4,4,1,4,1,4,2,2,2,2,2,2,2,2,2,2,2,1,4,2,1,2,2,1,2,1,1,4,1])
theorem ok1504 : check dd1504 yy1504 7 pf1504 := by decide +kernel
theorem good1504 : Passes dd1504 yy1504 7 := checkSound (by intro z h;simp only [dd1504,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf1504 ok1504
def pf1505 : Proof := (.done [1,3,1,1,1,1,1,1,1,1,1,1,1,1])
theorem ok1505 : check dd1505 yy1505 7 pf1505 := by decide +kernel
theorem good1505 : Passes dd1505 yy1505 7 := checkSound (by intro z h;simp only [dd1505,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf1505 ok1505
def pf1506 : Proof := (.done [8,8,8,16,8,2,2,4,4,2,4,2,8,8,4,8,2,2,8,4,4,4,2,4,8,8,4,4,4,8,2,4,8,2,16,4,8,4,4,8,4,8,4,16,8,2,8,16,8,8,16,8,2,4,2,4,2,2,4,4,4,4,4,8,8,8,4,8,8,8,8,8,4,16,2,4,1,3,1,1,1,1,1,1,1,1,1,1,1,1])
theorem ok1506 : check dd1506 yy1506 7 pf1506 := by decide +kernel
theorem good1506 : Passes dd1506 yy1506 7 := checkSound (by intro z h;simp only [dd1506,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf1506 ok1506
#print axioms good1506
end Quick
