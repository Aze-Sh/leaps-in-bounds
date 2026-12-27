import CoverTrace29
open F5 Finset
namespace Cov29
set_option maxHeartbeats 2600000
set_option maxRecDepth 23000
variable {X : Finset V} {F Q T : Family} {f : Fin 11 → V}
  {k a b L v : ℕ} {t : Bool} {db : Vault}


variable {seed : Bucket} {r : ℕ}

theorem roomFor (hf : Labels X f) (d : Pass28.Data 11 X F)
    (old : already f F seed)
    (kind : ∀ u∈Q, u∈F ∧ u.card=r)
    (foreign : ∀ u∈Q, ∀ j∈seed, u ≠ rel f j) :
    C29Bits.InPool f (stepPool seed r) Q := by
  intro u hu
  obtain ⟨mu,sz⟩ := kind u hu
  obtain ⟨i,mi,eq⟩ := mkLabel hf d.size (d.sub _ mu) sz
  have mi' := List.mem_filter.mp mi
  have bound : i<2048 := List.mem_range.mp mi'.1
  have size : F5.pop i 11=r := beq_iff_eq.mp mi'.2
  have ok (y) (my : y∈seed) : pass 11 i y := by
    rw [passOk hf.1,eq]
    exact d.ap _ mu _ (old _ my) (foreign _ hu _ my)
  refine ⟨i,bound,?_,eq⟩
  simp only [stepPool,C29Fast.del,C29Fast.high,C29Fast.block,
    C29Bits.rawForce,C29Bits.rawTab]
  apply C29Bits.delBit.mpr
  refine ⟨C29Bits.delBit.mpr ⟨(C29Bits.highBit bound _).mpr size.ge,?_⟩,
    C29Bits.unmarked ok⟩
  apply Bool.eq_false_iff.mpr
  intro bad
  have e := (C29Bits.highBit bound (r+1)).mp bad
  omega


def extraCount (s : Bucket) (k : ℕ) := (s.filter fun y => pop y 11 == k).length

theorem cardAtMost (hf : Labels X f) (k : ℕ) :
    ((F.filter fun y => y.card=k) ∩ (seed.map (rel f)).toFinset).card ≤ extraCount seed k := by
  have sub : (F.filter fun y => y.card=k) ∩ (seed.map (rel f)).toFinset ⊆
      ((seed.filter fun y => pop y 11 == k).map (rel f)).toFinset := by
    intro u mu
    obtain ⟨l,h⟩ := mem_inter.mp mu
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have e := (mem_filter.mp l).2
    rw [C29Bits.sizeRel hf.1] at e
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ma,beq_iff_eq.mpr e⟩,rfl⟩)
  simpa only [extraCount,List.length_map] using (card_le_card sub).trans (List.toFinset_card_le _)

theorem fromSeed (h : Done db seed k t) (d : Pass28.Data 11 X F)
    (enough : k ≤ Fast.blocks F 4)
    (triple : t=true → extraCount seed 3 + 1 ≤ Fast.blocks F 3)
    (marked : Present 11 X F seed) : Claim db X F := by
  obtain ⟨f,hf,old⟩ := marked
  obtain ⟨l,w,z⟩ := h
  simp only [startOK,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    decide_eq_true_eq,C29Bits.rawPop] at w
  let Y := F.filter fun i => i.card=3
  let prev := (seed.map (rel f)).toFinset
  have n : count3 t ≤ (Y \ prev).card := by
    cases t with
    | false => exact Nat.zero_le _
    | true =>
      have a : extraCount seed 3+1 ≤ Y.card := triple rfl
      have b : (Y ∩ prev).card ≤ extraCount seed 3 := cardAtMost hf 3
      have c := card_sdiff_add_card_inter Y prev
      change 1 ≤ _
      omega
  obtain ⟨Q,q,sz⟩ := exists_subset_card_eq (s:=F.filter (fun i => i.card=4)) enough
  obtain ⟨T,v,st⟩ := exists_subset_card_eq n
  have q0 : ∀ u∈Q,u∈F ∧ u.card=4 := fun _ mu => mem_filter.mp (q mu)
  have v0 : ∀ u∈T,u∈F ∧ u.card=3 := fun _ mu => mem_filter.mp (mem_sdiff.mp (v mu)).1
  refine route z hf d (Q:=Q) (T:=T) ⟨?_,q0,v0,sz,st,?_,?_⟩
  · intro i hi
    exact old _ (w.1.2 _ (List.mem_range.mpr hi))
  · apply roomFor hf d old q0
    intro u mu j mj eq
    have c := (q0 _ mu).2
    have p := card_pos.mpr (show Q.Nonempty from ⟨u,mu⟩)
    rw [eq,C29Bits.sizeRel hf.1] at c
    have r := w.2 _ mj
    omega
  · cases t with
    | false =>
      intro u mu
      have p := card_pos.mpr (show T.Nonempty from ⟨u,mu⟩)
      change T.card=0 at st
      omega
    | true =>
      rw [triples,if_pos rfl]
      apply roomFor hf d old v0
      intro u mu j mj eq
      exact (mem_sdiff.mp (v mu)).2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,mj,eq.symm⟩))

#print axioms fromSeed
end Cov29
