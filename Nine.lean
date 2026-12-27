import Links
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

set_option maxHeartbeats 4000000

theorem nineExclusion (h : Pack X I B) (hx : X.card=12) {L : Finset ι}
    (ls : L ⊆ I) (lc : L.card=9) (four : ∀ i ∈ L, (B i).card=4)
    (lin : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1) :
    (I.filter (fun i => (B i).card=5)).card ≤ 4 := by
  let F := I.filter (fun i => (B i).card=5)
  have a := linkCount h hx ls lc four lin
  let R := avoid X L B
  have rel (x : α) (mx : x ∈ X) := missed h hx ls lc four lin x mx
  have subX (x : α) (mx : x ∈ X) : R x ⊆ X := insert_subset mx sdiff_subset
  have closure (x) (mx : x ∈ X) (y) (my : y ∈ R x) : R y = R x := by
    have sy := subX x mx my
    symm
    refine eq_of_subset_of_card_le ?_ (by unfold R; rw [(rel y sy).1,(rel x mx).1])
    intro z mz
    by_cases eq : z=y
    · exact mem_insert.mpr (Or.inl eq)
    refine mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨subX x mx mz,?_⟩))
    intro c
    obtain ⟨i,hi,zi⟩ := mem_biUnion.mp c
    obtain ⟨li,yi⟩ := mem_filter.mp hi
    exact eq (card_le_one.mp ((rel x mx).2 i li) _ (mem_inter.mpr ⟨mz,zi⟩)
        _ (mem_inter.mpr ⟨my,yi⟩))
  have hit (i) (mi : i ∈ F) : ∃ x ∈ B i, R x ⊆ B i := by
    obtain ⟨fi,ci⟩ := mem_filter.mp mi
    by_contra! miss
    have bd (j) (mj : j ∈ L) : (B i ∩ B j).card ≤ 2 :=
      h.meet i fi j (ls mj) (by rintro rfl; have := four i mj; omega)
    have even (j) (mj : j ∈ L) : (B i ∩ B j).card = 0 ∨ (B i ∩ B j).card = 2 := by
      have v := bd j mj
      by_contra! bad
      obtain ⟨x,mem⟩ := card_pos.mp (show 0 < (B i ∩ B j).card by omega)
      obtain ⟨xi,xj⟩ := mem_inter.mp mem
      have mx := h.sub i fi xi
      let J := L.filter (x ∈ B ·)
      have jc : J.card = 3 := a.1 x mx
      have jj : j ∈ J := mem_filter.mpr ⟨mj,xj⟩
      let U k := (B i ∩ B k).erase x
      have bound := sum_le_card_nsmul (J.erase j) (fun k => (U k).card) 1 (by
        intro k mk
        obtain ⟨lk,xk⟩ := mem_filter.mp (show k ∈ J from (mem_erase.mp mk).2)
        unfold U
        rw [card_erase_of_mem (mem_inter.mpr ⟨xi,xk⟩)]
        have := bd k lk
        omega)
      rw [smul_eq_mul,card_erase_of_mem jj,jc] at bound
      have uj : (U j).card=0 := by unfold U;rw [card_erase_of_mem mem];omega
      have le := card_biUnion_le (s:=J) (t:=U)
      rw [← add_sum_erase _ _ jj,uj] at le
      have sub : B i \ R x ⊆ J.biUnion U := by
        intro y my
        obtain ⟨yi,yn⟩ := mem_sdiff.mp my
        have ne : y ≠ x := fun e => yn (mem_insert.mpr (Or.inl e))
        have inU : y ∈ J.biUnion B := by
          by_contra nu
          exact yn (mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨h.sub i fi yi,nu⟩)))
        obtain ⟨k,mk,yk⟩ := mem_biUnion.mp inU
        exact mem_biUnion.mpr ⟨k,mk,mem_erase.mpr ⟨ne,mem_inter.mpr ⟨yi,yk⟩⟩⟩
      have size := card_le_card sub
      have sm := card_sdiff_add_card_inter (B i) (R x)
      have sm' := card_le_card (show B i ∩ R x ⊆ R x from inter_subset_right)
      have sz : (R x).card = 3 := (rel x mx).1
      exact miss x xi ((show R x = B i ∩ R x from
        (eq_of_subset_of_card_le inter_subset_right (by omega)).symm) ▸ inter_subset_left)
    have s1 := sum_congr (s₁:=L) rfl (fun j mj =>
       show (B i ∩ B j).card = 2*(if (B i ∩ B j).card=2 then 1 else 0) by
        rcases even j mj with e | e <;> rw [e] <;> decide)
    rw [← mul_sum,← sumLoads] at s1
    have s2 := sum_congr (s₁:=B i) rfl fun x m => a.1 x (h.sub i fi m)
    rw [sum_const,smul_eq_mul,ci] at s2
    rw [s2] at s1
    omega
  have big (i) (mi : i ∈ F) : 3 ≤ (X.filter (fun x => R x ⊆ B i)).card := by
    obtain ⟨x,mx,sm⟩ := hit i mi
    have mem := h.sub i (mem_filter.mp mi).1 mx
    have sz : (R x).card = 3 := (rel x mem).1
    exact sz.ge.trans (card_le_card (fun y my => mem_filter.mpr ⟨subX x mem my,by rw [closure x mem y my];exact sm⟩))
  have little (x) (mx : x ∈ X) : (F.filter (fun i => R x ⊆ B i)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i mi j mj
    obtain ⟨li,si⟩ := mem_filter.mp mi
    obtain ⟨lj,sj⟩ := mem_filter.mp mj
    by_contra ne
    have v := (card_le_card (subset_inter si sj)).trans
      (h.meet i (mem_filter.mp li).1 j (mem_filter.mp lj).1 ne)
    have sz : (R x).card = 3 := (rel x mx).1
    omega
  have p := sum_le_sum big
  have q := sum_le_sum little
  simp only [card_filter] at p q
  rw [sum_comm] at p
  rw [sum_const,smul_eq_mul] at p q
  change F.card ≤ 4
  omega
end Z
