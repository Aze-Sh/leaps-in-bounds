import WideOutreach
import TargetLists
import Elite8
import Elite9
import Elite10
import Elite11
import Elite12
import Elite13
import Elite14
import Elite15
namespace Narrow
open Mark F5
set_option maxHeartbeats 24000000
set_option maxRecDepth 78000
def co32 : Bins := [k11v32,k11v33,k11v34,k11v35]
theorem done32 : ∀ v ∈ co32, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co32,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit32
  · exact limit33
  · exact limit34
  · exact limit35
def co36 : Bins := [k11v36,k11v37,k11v38,k11v39]
theorem done36 : ∀ v ∈ co36, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co36,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit36
  · exact limit37
  · exact limit38
  · exact limit39
def co40 : Bins := [k11v40,k11v41,k11v42,k11v43]
theorem done40 : ∀ v ∈ co40, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co40,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit40
  · exact limit41
  · exact limit42
  · exact limit43
def co44 : Bins := [k11v44,k11v45,k11v46,k11v47]
theorem done44 : ∀ v ∈ co44, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co44,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit44
  · exact limit45
  · exact limit46
  · exact limit47
def co48 : Bins := [k11v48,k11v49,k11v50,k11v51]
theorem done48 : ∀ v ∈ co48, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co48,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit48
  · exact limit49
  · exact limit50
  · exact limit51
def co52 : Bins := [k11v52,k11v53,k11v54,k11v55]
theorem done52 : ∀ v ∈ co52, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co52,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit52
  · exact limit53
  · exact limit54
  · exact limit55
def co56 : Bins := [k11v56,k11v57,k11v58,k11v59]
theorem done56 : ∀ v ∈ co56, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co56,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit56
  · exact limit57
  · exact limit58
  · exact limit59
def co60 : Bins := [k11v60,k11v61,k11v62,k11v63]
theorem done60 : ∀ v ∈ co60, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co60,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit60
  · exact limit61
  · exact limit62
  · exact limit63
#print axioms done60
end Narrow
