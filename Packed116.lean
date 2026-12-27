import PackedTree
import Upper28
open Finset F5
namespace Shape29
set_option maxHeartbeats 2900000
set_option maxRecDepth 16000
open Packed Fast
variable {s : Bucket} {out : Bins} {d : Packed.Table}

/-- Packed checker on the unchosen 24 four-sets, allowing the
    initial list to specify a further four-set. -/
theorem packed24 {tr : Packed.Tree} (num : (s.filter fun a => pop a 11 == 4).length+24 ≤ 25)
    (labels : Packed.equalNames d s) (adj : Packed.adjacency d) (ok : Packed.valid d)
    (proof : Packed.run d out s (2^d.size-1) 24 tr) :
    Pass28.Move 11 4 24 25 s out := by
  intro X F maps m r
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
  change 25 ≤ Y.card at m
  obtain ⟨Q,h,c⟩ := exists_subset_card_eq (show 24 ≤ (Y \ prev).card by
    have := card_sdiff_add_card_inter Y prev;omega)
  have z (i) (mi : i ∈ Q) := mem_filter.mp (show i ∈ Y from (mem_sdiff.mp (h mi)).1)
  have fix : fixed 11 4 X Q := ⟨maps.size,fun i a j b => maps.ap i (z _ a).1 j (z _ b).1,
    fun i mi => ⟨maps.sub i (z _ mi).1,(z _ mi).2⟩⟩
  have room' : room f Q (candidates 11 4 s) := by
    apply startRoom (P:=prev) hf fix
    · intro u mu v mv
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mv)
      exact maps.ap u (z _ mu).1 _ (p _ ma) (fun e => (mem_sdiff.mp (h mu)).2 (e.symm ▸
        (show rel f a ∈ prev from List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ma,rfl⟩))))
    exact fun u mu => List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,mu,rfl⟩)
  apply Packed.sound hf tr adj ok fix.2.1 (fun i mi => (z _ mi).1) c p _ proof
  intro x mx
  obtain ⟨a,ma,e⟩ := room' x mx
  rw [of_decide_eq_true labels] at ma
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp ma
  have q := List.mem_range.mp mj
  exact ⟨j,q,by simp [Nat.testBit_two_pow_sub_one,q],e⟩

#print axioms packed24
end Shape29
