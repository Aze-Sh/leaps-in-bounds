import FastGrid
open Finset
open F5 (Bucket Bins pop mask popMask has3 conflicts)
namespace Light
open Quick (b allHit gridSound)
abbrev V := Fin 30
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
def members (Y W : Bucket) (k : ℕ) : Bucket :=
  ((Y.zip W).filter fun p => (p.2).testBit k).map Prod.fst
def paint (D Y W : Bucket) (cap : ℕ) :=
  decide (Y.length ≤ W.length) && (Y.zip W).all (fun p => decide (p.1 < b) &&
    decide (pop p.1 28 ≤ 10 + pop p.2 cap)) &&
  (List.range cap).all (fun k => allHit D (members Y W k) (members Y W k))

def Legal (D Y : Bucket) (J : Finset V) (g : V → ℕ) : Prop :=
  (∀ i ∈ J, g i ∈ Y ∧ g i < b) ∧
  (∀ i ∈ J, ∀ j ∈ J, i≠j → conflicts D (g i) (g j)=false) ∧
  (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, i≠j → i≠k → j≠k → has3 (g i &&& g j &&& g k)=false)

def Small (D : Bucket) := ∀ z ∈ D, z < b
def Passes (D Y : Bucket) (n : ℕ) : Prop :=
  ∀ (J : Finset V) (g : V → ℕ), Legal D Y J g → (∑ i ∈ J, (pop (g i) 28-10)) ≤ n

variable {D Y W : Bucket} {k : ℕ}
theorem paintSound (s : Small D) (c : paint D Y W k) : Passes D Y k := by
  intro J g p
  simp only [paint,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at c
  have seen (i) (mi : i ∈ J) : ∃ w, (g i,w) ∈ Y.zip W := by
    have m := (p.1 i mi).1
    rw [← List.map_fst_zip c.1.1] at m
    obtain ⟨⟨y,z⟩,hy,h⟩ := List.mem_map.mp m
    change y=g i at h
    exact ⟨z,h ▸ hy⟩
  choose! color pick using seen
  let C i := (range k).filter fun a => (color i).testBit a
  have count (i) (mi : i ∈ J) : pop (g i) 28 - 10 ≤ (C i).card := by
    have a : pop (g i) 28 ≤ 10 + pop (color i) k := (c.1.2 _ (pick i mi)).2
    rw [F5.countEq (color i)] at a
    rw [show (C i).card = _ from card_filter _ _]
    omega
  have dis : (↑J : Set V).PairwiseDisjoint C := by
    intro i mi j mj ne
    apply disjoint_left.mpr
    intro a ai aj
    obtain ⟨r,x⟩ := mem_filter.mp ai
    have y := (mem_filter.mp aj).2
    have sm (z) (mz : z ∈ members Y W a) : z < b := by
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mz
      exact (c.1.2 _ (List.mem_filter.mp mu).1).1
    have e (v) (m : v ∈ J) (t : (color v).testBit a) : g v ∈ members Y W a :=
      List.mem_map.mpr ⟨(g v,color v),List.mem_filter.mpr ⟨pick v m,t⟩,rfl⟩
    have t := gridSound sm sm s (c.2 a (mem_range.mp r)) _ (e i mi x) _ (e j mj y)
    rw [p.2.1 i mi j mj ne] at t
    contradiction
  have u := card_le_card (show J.biUnion C ⊆ range k from biUnion_subset.mpr (fun i _ => filter_subset _ _))
  rw [card_biUnion dis,card_range] at u
  exact (sum_le_sum count).trans u

inductive Proof
| done (colors : Bucket)
| split (pivot : ℕ) (yes no : Proof)
def check (D Y : Bucket) (k : ℕ) : Proof → Bool
| .done w => paint D Y w k
| .split v l r =>
  conflicts D v v && decide (pop v 28-10 ≤ k) &&
  check (v::D) (Y.filter (fun x => !conflicts D v x)) (k-(pop v 28-10)) l &&
  check D (Y.filter (· != v)) k r

theorem checkSound (s : Small D) (t : Proof) (c : check D Y k t) : Passes D Y k := by
  intro J g p
  induction t generalizing D Y k J with
  | done w => exact paintSound (W:=w) s c J g p
  | split v l r ih jh =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at c
    by_cases found : ∃ i ∈ J, g i=v
    · obtain ⟨i,mi,rfl⟩ := found
      have sm : Small (g i::D) := by
        intro u mu
        rcases List.mem_cons.mp mu with rfl|h
        · exact (p.1 _ mi).2
        exact s _ h
      have next : Legal (g i::D) (Y.filter (fun x => !conflicts D (g i) x)) (J.erase i) g := by
        refine ⟨?_,?_,?_⟩
        · intro j mj
          obtain ⟨ne,m⟩ := mem_erase.mp mj
          obtain ⟨a,b⟩ := p.1 j m
          exact ⟨List.mem_filter.mpr ⟨a,by simp [p.2.1 _ mi _ m ne.symm]⟩,b⟩
        · intro j mj u mu ne
          obtain ⟨ji,a⟩ := mem_erase.mp mj
          obtain ⟨ui,b⟩ := mem_erase.mp mu
          have h := p.2.1 _ a _ b ne
          rw [conflicts] at h ⊢
          rw [List.any_cons,p.2.2 _ a _ b _ mi ne ji ui,h]
          rfl
        · exact fun _ a _ b _ d => p.2.2 _ (mem_erase.mp a).2 _ (mem_erase.mp b).2 _ (mem_erase.mp d).2
      have u := ih sm c.1.2 _ next
      rw [← add_sum_erase _ _ mi]
      omega
    · apply jh s c.2 _ ⟨?_,p.2⟩
      intro i mi
      obtain ⟨h,b⟩ := p.1 i mi
      have e : g i ≠ v := fun e => found ⟨i,mi,e⟩
      exact ⟨List.mem_filter.mpr ⟨h,by simp [e]⟩,b⟩
#print axioms checkSound
end Light
