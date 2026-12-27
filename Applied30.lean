import Out30
import Verify30
import LP0
import BCase0
import BCase1
import BCase2
import BCase3
import BCase4
import BCase5
import BCase6

open Finset Z R2
namespace G30
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
theorem valid0 : HOK 12 h0 d0 e0 := by decide +kernel
theorem full0 : Exhausts d0 e0 y0 := rowSound part0_0_1024
theorem fee0 : g0.length ≤ 8 := by decide +kernel
theorem valid1 : HOK 11 h1 d1 e1 := by decide +kernel
theorem full1 : Exhausts d1 e1 y1 := rowSound part1_0_1024
theorem fee1 : g1.length ≤ 9 := by decide +kernel
theorem valid2 : HOK 11 h2 d2 e2 := by decide +kernel
theorem full2 : Exhausts d2 e2 y2 := rowSound part2_0_1024
theorem fee2 : g2.length ≤ 9 := by decide +kernel
theorem valid3 : HOK 11 h3 d3 e3 := by decide +kernel
theorem full3 : Exhausts d3 e3 y3 := rowSound part3_0_1024
theorem fee3 : g3.length ≤ 9 := by decide +kernel
theorem valid4 : HOK 11 h4 d4 e4 := by decide +kernel
theorem full4 : Exhausts d4 e4 y4 := rowSound part4_0_1024
theorem fee4 : g4.length ≤ 9 := by decide +kernel
theorem valid5 : HOK 11 h5 d5 e5 := by decide +kernel
theorem full5 : Exhausts d5 e5 y5 := rowSound part5_0_1024
theorem fee5 : g5.length ≤ 9 := by decide +kernel
theorem valid6 : HOK 11 h6 d6 e6 := by decide +kernel
theorem full6 : Exhausts d6 e6 y6 := rowSound part6_0_1024
theorem fee6 : g6.length ≤ 9 := by decide +kernel

theorem ext128 {A : Mat30} {S : Finset Pt} {i : Pt} {g : Pt → F5.V}
    (f : Free A) (sub : S ⊆ row A i) (hg : Set.InjOn g ↑S) (sz : S.card=12)
    (p : F5.Present 12 (S.image g) (project A i S g) h0) :
    extra A i S ≤ 26 := by
  have t := outside f sub hg valid0 p full0 weight0 (fun u => (u rfl).elim)
  have := fee0
  omega

theorem ext120 {A : Mat30} {i : Pt} {g : Pt → F5.V}
    (f : Free A) (hg : Set.InjOn g ↑(row A i)) (sz : (row A i).card=11)
    (ok : GoodExterior A i (row A i))
    (p : F5.Listed 11 ((row A i).image g) (project A i (row A i) g) LP30.cat) :
    extra A i (row A i) ≤ 28 := by
  obtain ⟨s,m,v⟩ := p
  simp only [LP30.cat,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · have t := outside f (Subset.refl _) hg valid1 v full1 weight1 (fun _ => ok)
    have := fee1
    omega
  · have t := outside f (Subset.refl _) hg valid2 v full2 weight2 (fun _ => ok)
    have := fee2
    omega
  · have t := outside f (Subset.refl _) hg valid3 v full3 weight3 (fun _ => ok)
    have := fee3
    omega
  · have t := outside f (Subset.refl _) hg valid4 v full4 weight4 (fun _ => ok)
    have := fee4
    omega
  · have t := outside f (Subset.refl _) hg valid5 v full5 weight5 (fun _ => ok)
    have := fee5
    omega
  · have t := outside f (Subset.refl _) hg valid6 v full6 weight6 (fun _ => ok)
    have := fee6
    omega
#print axioms ext128
#print axioms ext120
end G30
