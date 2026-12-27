import CheckHeavy
import ScreenGroup36
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf288 : Proof := (.done [4,8,8,4,4,4,4,4,4,2,16,1,16,1,1,8,1,16,16,16,16,2,16,16,1,8,16,8,8,4,4,4,4,4,4,2,2,16,16,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,8,1,1,1,1,1,1,1,1,1,8,32,1,8,32,1,1,1,8,8,1,1,1,2,1,1,1,1,1,1,2,1,32,32,2,8,4,1,32,1,1,9,1,8,1,1,1,1,1,1,8,8,32,1,1,8,1,32,4,1,4,1,32,4,12,4,4,4,1,2,4,4,1,1,4,8,8,2,4,4,4,8,8,2,2,8,16,4,4,4,4,4,32,4,4,4,4,4,4,1,1,32,8,8,4,4,32,2,4,4,8,8,8,4,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,2,1,1,1,16,1,16,1,1,1,3,1,1,8,2,32,1,1,1,1,8,1,1,1,1,3,1,1,1,2,16,4,16,16,1,1,1,1,1,1,1,1,1,1,1,3,1,1,2,2,2,2,2,1,2,1,8,2,1,1,2,1,1,32,16,16,32,16,1,1,2,2,1,8,1,1,4,8,8,1,8,1,2,1,1,1,16,1,8,16,16,32,4,16,16,16,16,2,8,1,1,8,8,8,8,4,4,4,8,1,1,1,1,1,1,1,2,2,1,4,2,8,1,2,16,16,4,4,2,1,1,2,2,32,2,2,32,2,8,8,2,8,8,8,8,8,4,2,1,2,1,1,8,2,2,2,1,2,2,8])
theorem ok288 : check dd288 yy288 7 pf288 := by decide +kernel
theorem good288 : Passes dd288 yy288 7 := checkSound (by intro z h;simp only [dd288,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf288 ok288
def pf289 : Proof := (.done [8,2,2,4,8,4,8,4,4,4,1,8,2,1,1,2,4,2,2,4,4,4,4,2,1,4,2,8,8,2,4,8,1,4,2,1,2,1,2,1,32,2,2,2,16,16,2,10,2,2,2,2,2,2,2,1,2,3,1,4,1,1,8,8,8,8,8,2,10,2,2,2,2,2,1,2,1,1,1,1,2,1,1,1,8,10,2,8,2,8,4,2,2,2,2,2,2,2,2,2,2,2,2,1,8,1,1,2,2,8,2,8,2,2,1,16,2,8,32,1,2,2,8,16,8,1,2,10,2,2,2,2,2,8,4,8,8,8,8,2,1,1,1,4,32,8,1,1,1,2,4,8,4,4,2,2,16,1,3,2,1,1,1,1,16,1,2,2,2,1,2,2,2,2,2,2,1,2,1,4,2,2,2,1,1,1,1,1,1,1,4,1,8,8,8,8,8,8,8,4,8,2,2,8,8,8,2,8,8,2,1,8,8,2,2,2,32,2,2,2,6,2,16,2,2,32,2,2,2,2,4,2,1,16,8,1,16,4,2,4,8,8,4,1,2,16,8,2,1,16,2,2,2,16,2,1,16,4,8,2,2,1,8,8,8,2,2,4,2,2,8,32,2,2,8,2,2,1,16,2,16,2,2,16,2])
theorem ok289 : check dd289 yy289 7 pf289 := by decide +kernel
theorem good289 : Passes dd289 yy289 7 := checkSound (by intro z h;simp only [dd289,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf289 ok289
def pf290 : Proof := (.done [8,8,2,2,4,4,4,4,16,4,8,8,8,8,2,8,8,8,1,1,3,2,1,1,2,2,2,2,1,1,2,2,1,1,2,2,1,2,2,1,2,2,2,2,1,1,1,16,1,8,2,2,1,2,4,4,4,4,4,4,2,2,2,2,16,2,2,2,1,4,1,1,4,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,8,2,2,2,2,2,4,4,4,4,1,1,2,1,1,1,1,1,1,1,1,1,8,2,2,2,2,1,3,2,16,1,2,2,2,1,8,1,2,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,4,1,1,1,1,1,4,16,1,8,8,8,4,8,8,1,4,8,8,8,1,4,2,2,1,1,1,8,1,1,4,1,1,1])
theorem ok290 : check dd290 yy290 7 pf290 := by decide +kernel
theorem good290 : Passes dd290 yy290 7 := checkSound (by intro z h;simp only [dd290,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf290 ok290
def pf291 : Proof := (.done [1,1,1,1,2,1,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,2,2,2,1,2,2,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,2,1,1,1,1,4,1,1,2,1,1,2,2,4,4,1,1,2,2,4,4,8,4,4,4,4,4,4,4])
theorem ok291 : check dd291 yy291 7 pf291 := by decide +kernel
theorem good291 : Passes dd291 yy291 7 := checkSound (by intro z h;simp only [dd291,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf291 ok291
def pf292 : Proof := (.done [8,4,8,2,8,8,2,8,8,8,8,8,8,8,1,2,2,2,2,2,8,2,8,1,1,1,8,8,2,2,2,2,2,8,8,8,8,1,1,1,1,8,4,8,4,2,10,8,2,2,2,2,2,8,2,2,8,8,8,8,8,8,8,4,2,8,2,2,2,2,1,1,1,2,2,2,4,2,2,2,2,2,2,2,1,4,8,2,8,2,8,8,4,8,4,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,8,8,1,1,3,1,1,2,1,2,1,1,1,1,2,1,2,2,4,2,1,1,1,1,1,1,1,2,4,2,2,2,2,2,2,1,3,2,2,1,1,2,2,2,1,2,1,2,1,1,2,2,2,4,2,2,2,4,1,2,1,1])
theorem ok292 : check dd292 yy292 7 pf292 := by decide +kernel
theorem good292 : Passes dd292 yy292 7 := checkSound (by intro z h;simp only [dd292,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf292 ok292
def pf293 : Proof := (.done [1,3,2,1,1,2,1,1,2,1,1,2,8,2,2,8,8,2,2,2,2,2,1,2,1,1,1,1,1,1,8,8,2,8,8,2,2,8,2,2,2,2,2,2,2,2,2,4,2,2,2,2,2,8,8,8,4,8,8,1,1,8,4,4,4,8,4,4,4,8,1,2,1,4,8,8,2,1,8,16,4,4,4,8,4,1,8,4,4,4,4,4,16,4,2,2,2,2,1,2,2,1,1,1,8,4,4,4])
theorem ok293 : check dd293 yy293 7 pf293 := by decide +kernel
theorem good293 : Passes dd293 yy293 7 := checkSound (by intro z h;simp only [dd293,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf293 ok293
def pf294 : Proof := (.done [1,8,1,1,2,8,1,1,4,4,4,4,4,8,1,2,8,2,2,2,2,2,2,2,2,2,2,2,2,2,4,4,4,4,4,4,4,4,4,4,4,4,4,2,2,4,4,2,2,8,1,1,8,1,1,16,1,1,1,1,8,1,4,1,8,8,8,1,16,8,10,2,16,8,8,2,2,2,8,1,1,8,1,1,2,1,1,1,3,1,2,8,8,8,2,2,8,1,2,1,1,2,2,2,2,8,2,1,2,1,1,8,1,8,1,1,1,5,1,1,1,1,1,1,1,1,1,8,1,1,4,1,8,8,8,1,1,8,1,8,8,1,2,2,2,2,4,2,2,2,2,2,2,16,2,2,2,2,2,4,2,4,1,1,1,1,1,2,2,4,4,2,16,2,1,16,2,1,1,8,16,2,1,2,2,2])
theorem ok294 : check dd294 yy294 7 pf294 := by decide +kernel
theorem good294 : Passes dd294 yy294 7 := checkSound (by intro z h;simp only [dd294,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf294 ok294
def pf295 : Proof := (.done [2,8,4,8,8,2,4,2,16,8,2,8,2,4,1,1,8,8,8,1,8,16,16,8,16,1,8,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,16,2,16,1,2,2,2,2,2,2,2,8,8,16,2,4,2,1,4,2,4,8,4,4,2,8,4,2,2,2,4,4,4,1,4,4])
theorem ok295 : check dd295 yy295 7 pf295 := by decide +kernel
theorem good295 : Passes dd295 yy295 7 := checkSound (by intro z h;simp only [dd295,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf295 ok295
#print axioms good295
end Quick
