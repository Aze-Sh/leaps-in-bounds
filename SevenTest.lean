import Independent
open Finset F5
namespace Sharp
set_option maxHeartbeats 5000000
def Colors (s : Bucket) (C : Bins) :=
  decide (C.length ≤ 6) && C.all (fun L => L.all fun x => L.all fun y =>
    decide (2 ≤ pop (x &&& y) 12)) && s.all fun i => C.any (fun L => L.contains i)
def Test (s : Bucket) := FiniteList 12 s ∧ s.length=12 ∧
  ((candidates 12 4 s).length ≤ 12 ∨ ∃ C, Colors (s ++ candidates 12 4 s) C = true)
theorem test0 : Test [61, 488, 803, 916, 1202, 1349, 1610, 2246, 2330, 2641, 3209, 3620] := ⟨by decide +kernel,rfl,Or.inl (by decide +kernel)⟩
theorem test1 : Test [94, 421, 721, 906, 1256, 1305, 1574, 2402, 2601, 2836, 3141, 3218] := ⟨by decide +kernel,rfl,Or.inl (by decide +kernel)⟩
theorem test2 : Test [118, 421, 842, 1166, 1233, 1577, 1812, 2280, 2329, 2629, 2706, 3362] := ⟨by decide +kernel,rfl,Or.inl (by decide +kernel)⟩
theorem test3 : Test [121, 158, 738, 905, 1315, 1476, 1588, 2348, 2629, 2834, 3146, 3217] := ⟨by decide +kernel,rfl,Or.inl (by decide +kernel)⟩
theorem test4 : Test [121, 158, 850, 905, 1315, 1476, 1588, 2348, 2629, 2722, 3146, 3217] := ⟨by decide +kernel,rfl,Or.inl (by decide +kernel)⟩
theorem test5 : Test [188, 738, 782, 913, 1075, 1353, 1620, 2245, 2386, 2601, 3210, 3364] := ⟨by decide +kernel,rfl,Or.inl (by decide +kernel)⟩
theorem test6 : Test [206, 241, 868, 1301, 1322, 1618, 1673, 2377, 2450, 2588, 2595, 3236] := ⟨by decide +kernel,rfl,Or.inl (by decide +kernel)⟩
theorem test7 : Test [217, 362, 436, 1543, 1592, 1984, 2642, 2721, 2828, 3172, 3210, 3345] := ⟨by decide +kernel,rfl,Or.inl (by decide +kernel)⟩
theorem test8 : Test [217, 362, 436, 1549, 1648, 1922, 2582, 2728, 2881, 3107, 3268, 3352] := ⟨by decide +kernel,rfl,Or.inl (by decide +kernel)⟩
theorem test9 : Test [409, 614, 1114, 1349, 1442, 1577, 1684, 2213, 2326, 2408, 2641, 2698] := ⟨by decide +kernel,rfl,Or.inr ⟨[[15, 51, 195, 771, 3075], [409, 1114, 1684, 60, 204, 240], [1349, 1577, 2408, 780, 3084, 3840], [1442, 2326, 816, 3120], [2641, 2698, 960, 3264], [614, 2213]], by decide +kernel⟩⟩
theorem test10 : Test [740, 796, 803, 1102, 1137, 1417, 1682, 2197, 2218, 2386, 2633, 3364] := ⟨by decide +kernel,rfl,Or.inr ⟨[[796, 803, 27, 45, 54], [740, 1102, 195, 325, 390], [1137, 1417, 216, 360, 432], [1682, 1541, 1576, 1856], [2197, 2218, 2386, 2633, 2566, 2608, 2944], [3364, 3075, 3096, 3264]], by decide +kernel⟩⟩
theorem checked (s : Bucket) (m : s ∈ base12) : Test s := by
  simp only [base12,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4
  · exact test5
  · exact test6
  · exact test7
  · exact test8
  · exact test9
  · exact test10
end Sharp
