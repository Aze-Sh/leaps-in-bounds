import Terms28
import PackedTree
open Finset F5
namespace Packed
open Fast (blocks)
set_option maxHeartbeats 2600000
variable {out : Bins} {s : Bucket} {n t : ℕ} {tb : Table}
theorem expand {tr : Tree} (size : (s.filter fun a => pop a 11 == 4).length+n ≤ t)
    (eq : equalNames tb s) (ad : adjacency tb) (ok : valid tb)
    (pf : run tb out s (2^tb.size-1) n tr) : Pass28.Move 11 4 n t s out := by
  intro X F d m r
  obtain ⟨f,hf,p⟩ := r
  let Y := F.filter fun u => u.card=4
  let prev := (s.map (rel f)).toFinset
  have bound : (Y ∩ prev).card ≤ (s.filter fun a => pop a 11 == 4).length := by
    have sub : Y ∩ prev ⊆ ((s.filter fun a => pop a 11 == 4).map (rel f)).toFinset := by
      intro u mu
      obtain ⟨l,h⟩ := mem_inter.mp mu
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      have e := (mem_filter.mp l).2
      rw [rel,card_image_of_injective _ hf.1,decSize] at e
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ma,beq_iff_eq.mpr e⟩,rfl⟩)
    simpa only [List.length_map] using (card_le_card sub).trans (List.toFinset_card_le _)
  change t ≤ Y.card at m
  obtain ⟨Q,h,c⟩ := exists_subset_card_eq (show n ≤ (Y \ prev).card by
    have := card_sdiff_add_card_inter Y prev;omega)
  have z (i) (mi : i ∈ Q) := mem_filter.mp (show i ∈ Y from (mem_sdiff.mp (h mi)).1)
  have fix : fixed 11 4 X Q := ⟨d.size,fun i a j b => d.ap i (z _ a).1 j (z _ b).1,
    fun i mi => ⟨d.sub i (z _ mi).1,(z _ mi).2⟩⟩
  have room' : room f Q (candidates 11 4 s) := by
    apply startRoom (P:=prev) hf fix
    · intro u mu v mv
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mv)
      exact d.ap u (z _ mu).1 _ (p _ ma) (fun e => (mem_sdiff.mp (h mu)).2 (e.symm ▸
        (show rel f a ∈ prev from List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ma,rfl⟩))))
    exact fun u mu => List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,mu,rfl⟩)
  refine sound hf tr ad ok fix.2.1 (fun i mi => (z _ mi).1) c p ?_ pf
  intro x mx
  obtain ⟨u,m,e⟩ := room' x mx
  rw [of_decide_eq_true eq] at m
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
  have v := List.mem_range.mp mj
  exact ⟨j,v,by simp [Nat.testBit_two_pow_sub_one,v],e⟩
#print axioms expand
end Packed
