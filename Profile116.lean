import Six116
import Seal116
import Gate116x0
import Gate116x1
import Gate116x2
open Finset
open Z (Pack weight load)
open F5 (V Family Bucket Bins Present Listed)
open Fast (blocks)
open Pass28 (go stop)
namespace Shape29
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000
variable {X I : Finset V} {B : V → Finset V}

/-- Completion from a six-set. The marked four-block is disjoint
    from it. Up to relabeling there are three ways to attach both
    five-sets, only the first of which admits 24 more four-sets. -/
theorem completeSix (h : Pack X I B) (hx : X.card=11) (hi : I.card=28)
    (w : weight I B=116) {r : V} (mr : r∈I) (sr : (B r).card=6) :
    Present 11 X (I.image B) special := by
  obtain ⟨⟨j,mj,sj,sep⟩,p,q⟩ := sixShape h hx hi w mr sr
  have d := G28.prep h hx
  have seed := startSix hx d.sub (mem_image_of_mem _ mr) (mem_image_of_mem _ mj) sr sj sep
  obtain ⟨a,ma,u⟩ := moveX X (I.image B) d (by omega) seed
  have e : a=[1219,63,960] := List.mem_singleton.mp ma
  subst a
  obtain ⟨b,mb,v⟩ := moveY X (I.image B) d p.ge u
  have finish : Listed 11 X (I.image B) [special] := by
    simp only [baseTwo,List.mem_cons,List.not_mem_nil,or_false] at mb
    rcases mb with rfl|rfl|rfl
    · exact moveZ0 _ _ d q.ge v
    · exact moveZ1 _ _ d q.ge v
    exact moveZ2 _ _ d q.ge v
  obtain ⟨s,ms,t⟩ := finish
  rw [List.mem_singleton.mp ms] at t
  exact t

/-- All four possible profiles for a weight-116 projection onto
    eleven points. The profile conclusion itself needs no load bound. -/
theorem allShapes (h : Pack X I B) (hx : X.card=11) (hi : I.card=28)
    (w : weight I B=116) :
    Ordinary I B ∨ Present 11 X (I.image B) special := by
  by_cases a : ∃ i∈I,(B i).card=6
  · obtain ⟨i,mi,si⟩ := a
    exact Or.inr (completeSix h hx hi w mi si)
  left
  apply plain h hx hi w
  intro i mi
  have lim := ceiling h hx hi w _ mi
  have ne : (B i).card≠6 := fun e => a ⟨i,mi,e⟩
  omega

theorem divide (h : Pack X I B) (hx : X.card=11) (hi : I.card=28)
    (w : weight I B=116) (_loads : ∀ x∈X,7≤load I B x) :
    ((∀ i∈I,3≤(B i).card ∧ (B i).card≤5) ∧ Set.InjOn B ↑I ∧
    (Case (I.image B) 4 24 0 ∨ Case (I.image B) 5 22 1 ∨ Case (I.image B) 6 20 2)) ∨
      Present 11 X (I.image B) special :=
  allShapes h hx hi w

#check divide
#print axioms completeSix
#print axioms allShapes
#print axioms divide
end Shape29
