import Trace119
open F5 Finset
namespace Mark28
set_option maxHeartbeats 2600000
set_option maxRecDepth 23000
variable {X : Finset V} {F Q T : Family} {f : Fin 12 → V}
  {k a b L v : ℕ} {t : Bool} {db : Vault}


variable {seed : Bucket} {r : ℕ}

theorem roomFor (hf : Labels X f) (d : Fast.Data X F)
    (old : already f F seed)
    (kind : ∀ u∈Q, u∈F ∧ u.card=r)
    (foreign : ∀ u∈Q, ∀ j∈seed, u ≠ rel f j) :
    Cross13.InPool f (stepPool seed r) Q := by
  intro u hu
  obtain ⟨mu,sz⟩ := kind u hu
  obtain ⟨i,mi,eq⟩ := mkLabel hf d.size (d.sub _ mu) sz
  have mi' := List.mem_filter.mp mi
  have bound : i<4096 := List.mem_range.mp mi'.1
  have size : F5.pop i 12=r := beq_iff_eq.mp mi'.2
  have ok (y) (my : y∈seed) : pass 12 i y := by
    rw [passOk hf.1,eq]
    exact d.ap _ mu _ (old _ my) (foreign _ hu _ my)
  refine ⟨i,bound,?_,eq⟩
  simp only [stepPool,LinkFast.del,LinkFast.high,LinkFast.block,
    Cross13.rawForce,Cross13.rawTab]
  apply Cross13.delBit.mpr
  refine ⟨Cross13.delBit.mpr ⟨(Cross13.highBit bound _).mpr size.ge,?_⟩,
    Cross13.unmarked ok⟩
  apply Bool.eq_false_iff.mpr
  intro bad
  have e := (Cross13.highBit bound (r+1)).mp bad
  omega

theorem fromSeed (h : Done db seed k t) : Extension k t seed (contents db) := by
  intro X F d enough triple marked
  obtain ⟨f,hf,old⟩ := marked
  obtain ⟨l,w,z⟩ := h
  simp only [startOK,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    decide_eq_true_eq,Cross13.rawPop] at w
  have n : count3 t≤Fast.blocks F 3 := by
    cases t with
    | false => exact Nat.zero_le _
    | true => exact triple rfl
  obtain ⟨Q,q,sz⟩ := exists_subset_card_eq (s:=F.filter (fun i => i.card=4)) enough
  obtain ⟨T,v,st⟩ := exists_subset_card_eq (s:=F.filter (fun i => i.card=3)) n
  have q0 : ∀ u∈Q,u∈F ∧ u.card=4 := fun _ mu => mem_filter.mp (q mu)
  have v0 : ∀ u∈T,u∈F ∧ u.card=3 := fun _ mu => mem_filter.mp (v mu)
  refine route z hf d (Q:=Q) (T:=T) ⟨?_,q0,v0,sz,st,?_,?_⟩
  · intro i hi
    exact old _ (w.1.2 _ (List.mem_range.mpr hi))
  · apply roomFor hf d old q0
    intro u mu j mj eq
    have c := (q0 _ mu).2
    have p := card_pos.mpr (show Q.Nonempty from ⟨u,mu⟩)
    rw [eq,Cross13.sizeRel hf.1] at c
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
      have c := (v0 _ mu).2
      rw [eq,Cross13.sizeRel hf.1] at c
      have r := w.2 _ mj
      omega

#print axioms fromSeed
end Mark28
