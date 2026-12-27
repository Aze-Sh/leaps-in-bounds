import WideCheckHeavy
open Finset
open F5 (Bucket Bins pop)
open G30 (mask popMask has3 conflicts Pt)
namespace Wider
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
def Pair (D L K : Bucket) : Prop :=
  ∀ x ∈ L, ∀ y ∈ K, conflicts D x y = true
variable {D L K L' K' Y W : Bucket} {k : ℕ}
def tileOK (D L K : Bucket) :=
  D.all (fun z => decide (z<b)) && L.all (fun z => decide (z<b)) &&
  K.all (fun z => decide (z<b)) && allHit D L K
theorem tile (h : tileOK D L K) : Pair D L K := by
  simp only [tileOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact gridSound h.1.1.2 h.1.2 h.1.1.1 h.2
theorem flipTile (h : Pair D L K) : Pair D K L := by
  intro x mx y my
  have u := h y my x mx
  unfold conflicts at u ⊢
  rw [Nat.and_comm x y]
  exact u
theorem leftTile (h : Pair D L K) (p : Pair D L' K) : Pair D (L++L') K := by
  intro x m
  exact (List.mem_append.mp m).elim (h x) (p x)
theorem rightTile (h : Pair D L K) (p : Pair D L K') : Pair D L (K++K') := by
  intro x m y v
  exact (List.mem_append.mp v).elim (h x m y) (p x m y)
theorem combineTile (a : Pair D L L) (b : Pair D L K) (c : Pair D K K) :
    Pair D (L++K) (L++K) :=
  leftTile (rightTile a b) (rightTile (flipTile b) c)
def paid (Y W : Bucket) (cap : ℕ) :=
  decide (Y.length ≤ W.length) && (Y.zip W).all (fun p => decide (p.1 < b) &&
    decide (pop p.1 29 ≤ 11 + pop p.2 cap)) 
theorem tiledSound (c : paid Y W k) (pairs : ∀ j<k, Pair D (members Y W j) (members Y W j)) : Passes D Y k := by
  intro J g p
  simp only [paid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at c
  have seen (i) (mi : i ∈ J) : ∃ w, (g i,w) ∈ Y.zip W := by
    have m := (p.1 i mi).1
    rw [← List.map_fst_zip c.1] at m
    obtain ⟨⟨y,z⟩,hy,h⟩ := List.mem_map.mp m
    change y=g i at h
    exact ⟨z,h ▸ hy⟩
  choose! color pick using seen
  let C i := (range k).filter fun a => (color i).testBit a
  have count (i) (mi : i ∈ J) : pop (g i) 29 - 11 ≤ (C i).card := by
    have a : pop (g i) 29 ≤ 11 + pop (color i) k := (c.2 _ (pick i mi)).2
    rw [F5.countEq (color i)] at a
    rw [show (C i).card = _ from card_filter _ _]
    omega
  have dis : (↑J : Set Pt).PairwiseDisjoint C := by
    intro i mi j mj ne
    apply disjoint_left.mpr
    intro a ai aj
    obtain ⟨r,x⟩ := mem_filter.mp ai
    have y := (mem_filter.mp aj).2
    have e (v) (m : v ∈ J) (t : (color v).testBit a) : g v ∈ members Y W a :=
      List.mem_map.mpr ⟨(g v,color v),List.mem_filter.mpr ⟨pick v m,t⟩,rfl⟩
    have t := pairs a (mem_range.mp r) _ (e i mi x) _ (e j mj y)
    rw [p.2.1 i mi j mj ne] at t
    contradiction
  have u := card_le_card (show J.biUnion C ⊆ range k from biUnion_subset.mpr (fun i _ => filter_subset _ _))
  rw [card_biUnion dis,card_range] at u
  exact (sum_le_sum count).trans u

#print axioms tiledSound
end Wider
