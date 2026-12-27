import Catalogues
import Global28
open Finset F5
namespace Pass28
open Fast (blocks qOK qSound TreeQ)
set_option maxHeartbeats 2000000
structure Data (N : ℕ) (X : Finset V) (F : Family) : Prop where
  size : X.card=N
  sub : ∀ x ∈ F, x ⊆ X
  ap : apart F
variable {X : Finset V} {F : Family} {cat out : Bins} {s : Bucket} {N k n t : ℕ}

def Move (N k n t : ℕ) (s : Bucket) (out : Bins) : Prop :=
  ∀ (X : Finset V) (F : Family), Data N X F → t ≤ blocks F k →
  Present N X F s → Listed N X F out
theorem extendStep {tr : TreeQ}
    (size : (s.filter fun a => pop a N == k).length+n ≤ t)
    (proof : qOK N out s (candidates N k s) n tr) : Move N k n t s out := by
  intro X F d m r
  obtain ⟨f,hf,p⟩ := r
  let Y := F.filter fun u => u.card=k
  let prev := (s.map (rel f)).toFinset
  have bound : (Y ∩ prev).card ≤ (s.filter fun a => pop a N == k).length := by
    have sub : Y ∩ prev ⊆ ((s.filter fun a => pop a N == k).map (rel f)).toFinset := by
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
  have fix : fixed N k X Q := ⟨d.size,fun i a j b => d.ap i (z _ a).1 j (z _ b).1,
    fun i mi => ⟨d.sub i (z _ mi).1,(z _ mi).2⟩⟩
  have room' : room f Q (candidates N k s) := by
    apply startRoom (P:=prev) hf fix
    · intro u mu v mv
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mv)
      exact d.ap u (z _ mu).1 _ (p _ ma) (fun e => (mem_sdiff.mp (h mu)).2 (e.symm ▸
        (show rel f a ∈ prev from List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ma,rfl⟩))))
    exact fun u mu => List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,mu,rfl⟩)
  exact qSound hf tr fix.2.1 (fun i mi => (z _ mi).1) c p room' proof

theorem go (d : Data N X F) (old : Listed N X F cat) (m : t ≤ blocks F k)
    (proof : ∀ v ∈ cat, Move N k n t v out) : Listed N X F out := by
  obtain ⟨v,mv,r⟩ := old
  exact proof _ mv _ _ d m r

theorem stop (h : Listed N X F []) : False := by obtain ⟨s,m,_⟩ := h; simp at m


end Pass28
