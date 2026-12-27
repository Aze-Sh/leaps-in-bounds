import LinearFour
open Finset F5
namespace K13
open Sharp (Colors)
set_option maxRecDepth 19000
set_option maxHeartbeats 13000000
def Seal (n : ℕ) (u : Bucket) : Prop :=
  FiniteList 12 u ∧ u.length=n ∧ (u.all (fun x => decide (5≤pop x 12))) ∧
    ∃ C, Colors (u ++ candidates 12 4 u) C = true
theorem pure0 : Seal 12 [61, 488, 803, 916, 1202, 1349, 1610, 2246, 2330, 2641, 3209, 3620] := ⟨by decide +kernel,rfl,by decide +kernel,[[61, 803, 916, 1349, 2641, 3620], [488, 1202, 1610, 2246, 2330, 3209]],by decide +kernel⟩
theorem pure1 : Seal 12 [94, 421, 721, 906, 1256, 1305, 1574, 2402, 2601, 2836, 3141, 3218] := ⟨by decide +kernel,rfl,by decide +kernel,[[94, 2836, 3141, 3218, 2188], [906, 1256, 1574, 2402, 1856], [421, 721, 1305, 2601, 51]],by decide +kernel⟩
theorem pure2 : Seal 12 [118, 421, 842, 1166, 1233, 1577, 1812, 2280, 2329, 2629, 2706, 3362] := ⟨by decide +kernel,rfl,by decide +kernel,[[118, 842, 1166, 1812, 2706, 3362], [421, 1233, 1577, 2280, 2329, 2629]],by decide +kernel⟩
theorem pure3 : Seal 12 [121, 158, 738, 905, 1315, 1476, 1588, 2348, 2629, 2834, 3146, 3217] := ⟨by decide +kernel,rfl,by decide +kernel,[[738, 2629, 2834, 3146], [121, 158, 1588, 3217, 277, 432, 1304], [905, 1315, 1476, 2348, 165, 1037, 1192]],by decide +kernel⟩
theorem pure4 : Seal 12 [121, 158, 850, 905, 1315, 1476, 1588, 2348, 2629, 2722, 3146, 3217] := ⟨by decide +kernel,rfl,by decide +kernel,[[850, 2629, 2722, 3146, 2584, 3840], [121, 158, 102, 165, 195], [905, 1315, 1476, 3217, 1037, 1192, 1304], [1588, 2348, 277, 432]],by decide +kernel⟩
theorem pure5 : Seal 12 [188, 738, 782, 913, 1075, 1353, 1620, 2245, 2386, 2601, 3210, 3364] := ⟨by decide +kernel,rfl,by decide +kernel,[[188, 2245, 2601, 3210, 3364], [913, 1075, 1353, 1620, 2386], [738, 782]],by decide +kernel⟩
theorem pure6 : Seal 12 [206, 241, 868, 1301, 1322, 1618, 1673, 2377, 2450, 2588, 2595, 3236] := ⟨by decide +kernel,rfl,by decide +kernel,[[2450, 3236, 1472, 2752, 3840], [206, 868, 1322, 45, 54], [1673, 2377, 2588, 2595, 27], [241, 1301, 1618]],by decide +kernel⟩
theorem pure7 : Seal 12 [217, 362, 436, 1543, 1592, 1984, 2642, 2721, 2828, 3172, 3210, 3345] := ⟨by decide +kernel,rfl,by decide +kernel,[[217, 362, 436, 1984, 198, 325, 387], [1543, 1592, 30, 45, 51], [2642, 2721, 2828, 3172, 3210, 3345]],by decide +kernel⟩
theorem pure8 : Seal 12 [217, 362, 436, 1549, 1648, 1922, 2582, 2728, 2881, 3107, 3268, 3352] := ⟨by decide +kernel,rfl,by decide +kernel,[[362, 1922, 2881, 3107, 3352, 275], [1549, 2582, 71, 135, 142, 263], [217, 436, 1648, 3268, 101], [2728]],by decide +kernel⟩
theorem pure9 : Seal 12 [409, 614, 1114, 1349, 1442, 1577, 1684, 2213, 2326, 2408, 2641, 2698] := ⟨by decide +kernel,rfl,by decide +kernel,[[3075, 3084, 3120, 3264, 3840], [614, 2408, 2641, 240, 816, 960], [409, 2213, 2698, 15, 195, 204], [1349, 1577, 771, 780], [1114, 2326, 51, 60], [1442, 1684]],by decide +kernel⟩
theorem pure10 : Seal 12 [740, 796, 803, 1102, 1137, 1417, 1682, 2197, 2218, 2386, 2633, 3364] := ⟨by decide +kernel,rfl,by decide +kernel,[[1682, 2386, 1856, 2944, 3264], [2218, 3364, 1576, 2608, 3096], [1102, 2633, 1541, 2566, 3075], [740, 796, 2197, 54, 390, 432], [803, 1137, 1417, 45, 325, 360], [27, 195, 216]],by decide +kernel⟩
theorem pure (u : Bucket) (h : u ∈ base12) : Seal 12 u := by
  simp only [base12,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pure0
  · exact pure1
  · exact pure2
  · exact pure3
  · exact pure4
  · exact pure5
  · exact pure6
  · exact pure7
  · exact pure8
  · exact pure9
  · exact pure10
#print axioms pure
theorem mixed0 : Seal 11 [1084, 496, 716, 1414, 1123, 795, 2133, 2218, 2852, 3400, 3728] := ⟨by decide +kernel,rfl,by decide +kernel,[[1123, 795, 2133, 3400, 2626], [496, 2218, 2852, 165, 673, 2433], [1084, 716, 1414, 3728, 1161, 1541]],by decide +kernel⟩
theorem mixed1 : Seal 11 [1084, 496, 710, 1413, 1123, 795, 2133, 2218, 2852, 3400, 3728] := ⟨by decide +kernel,rfl,by decide +kernel,[[1084, 1413, 2133, 2852, 3400, 3728, 3078], [496, 710, 1123, 795, 2218, 201, 616, 673]],by decide +kernel⟩
theorem mixed2 : Seal 11 [1084, 496, 716, 1414, 1633, 795, 2133, 2218, 2852, 3400, 3728] := ⟨by decide +kernel,rfl,by decide +kernel,[[1084, 1414, 2218, 2852, 39, 102, 165], [1633, 795, 2133, 195, 1106, 2626, 3075], [3400, 3728, 1161, 2433], [496, 716]],by decide +kernel⟩
theorem mixed3 : Seal 11 [1084, 496, 716, 1413, 1633, 795, 2133, 2218, 2852, 3400, 3728] := ⟨by decide +kernel,rfl,by decide +kernel,[[1633, 195, 1094, 1106, 1218, 2626, 3075], [1084, 1413, 3728, 150, 1542, 3078], [2218, 2852, 39, 102, 1314], [496, 716, 795, 2133, 3400, 326]],by decide +kernel⟩
theorem mixed4 : Seal 11 [1798, 482, 920, 1228, 1648, 63, 2388, 2634, 2724, 3218, 3368] := ⟨by decide +kernel,rfl,by decide +kernel,[[1091, 1185, 1297, 1345, 1409, 1545, 1665, 3077, 3137, 3585], [3368, 329, 801, 2145, 2307, 2433, 2817], [920, 63, 3218, 209, 643, 2185, 2577], [1798, 1228, 1648, 2388, 2634, 2724, 581], [482, 389, 705, 833, 2241]],by decide +kernel⟩
theorem mixed5 : Seal 11 [1562, 1129, 2063, 1420, 118, 963, 2392, 2728, 3217, 3362, 3652] := ⟨by decide +kernel,rfl,by decide +kernel,[[1562, 1129, 2063, 1420, 963, 2392, 2728, 3217, 3362, 3652], [118, 277, 432, 561, 660, 788, 804, 816], [165, 293, 305, 533, 549]],by decide +kernel⟩
theorem mixed (u : Bucket) (h : u ∈ Fast.withTen) : Seal 11 u := by
  simp only [Fast.withTen,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact mixed0
  · exact mixed1
  · exact mixed2
  · exact mixed3
  · exact mixed4
  · exact mixed5
#print axioms mixed
end K13
