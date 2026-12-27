import NoSix120
open Finset Z
namespace Sharp
set_option maxHeartbeats 2500000
variable {X I L : Finset V} {B : V → Finset V}
theorem eightAny (h : Pack X I B) (hx : X.card=12) (hi : 21≤I.card) (ls : L ⊆ I)
    (lc : L.card=8) (four : ∀ i ∈ L, (B i).card=4) (lin : Linear L B) :
    (I.filter fun i => (B i).card=5).card ≤ 8 := by
  obtain ⟨Y,sy,yc,lh⟩ := inner h hx ls lc four lin
  let P := I.filter fun i => (B i).card=5
  let G := P.filter fun i => (B i ∩ Y).card ≤ 2
  let H := P.filter fun i => 3 ≤ (B i ∩ Y).card
  have ps : P ⊆ I := filter_subset _ _
  have gs : G ⊆ P := filter_subset _ _
  have hs : H ⊆ P := filter_subset _ _
  have hb : H.card ≤ 4 := by
    have b := sum_le_sum (s:=H) (f:=fun _ => 1) (g:=fun j => (B j ∩ Y).card.choose 3)
      (by
        intro i mi
        have u : 3 ≤ (B i ∩ Y).card := (mem_filter.mp mi).2
        exact Nat.choose_pos u)
    rw [sum_const,smul_eq_mul,mul_one] at b
    have p := tripleBudget (restrictPack h (hs.trans ps)) Y 3 0 (by decide)
    simp only [Nat.choose_zero_right,mul_one,yc] at p
    exact b.trans p
  have p12 := fiveBound (restrictPack h ps) hx.le (fun _ m => (mem_filter.mp m).2)
  have sm := card_union_le L P
  obtain ⟨r,mr,out⟩ := exists_mem_notMem_of_card_lt_card (show (L ∪ P).card<I.card by omega)
  have nr : r ∉ L := fun m => out (mem_union_left _ m)
  have ng : r ∉ G := fun m => out (mem_union_right _ (gs m))
  let A (i : V) := if i=r then Y else B i
  have ar : A r = Y := if_pos rfl
  have no (i) (mi : i ∈ L ∪ G) : i≠r := by
    rintro rfl
    exact (mem_union.mp mi).elim nr ng
  have eq (i) (mi : i ∈ L ∪ G) : A i=B i := if_neg (no i mi)
  have good (i) (mi : i ∈ L ∪ G) : (A i ∩ A r).card ≤ 2 := by
    rw [eq _ mi,ar]
    exact (mem_union.mp mi).elim (fun m => (lh _ m).trans (by decide)) (fun m => (mem_filter.mp m).2)
  have sub : L ∪ G ⊆ I := union_subset ls (gs.trans ps)
  have p : Pack X (insert r (L ∪ G)) A := by
    constructor
    · intro i mi
      rcases mem_insert.mp mi with e|v
      · rw [e,ar];exact sy
      rw [eq i v]; exact h.sub _ (sub v)
    intro i mi j mj ne
    rcases mem_insert.mp mi with e|u <;> rcases mem_insert.mp mj with f|v
    · exact (ne (e.trans f.symm)).elim
    · rw [e,inter_comm];exact good _ v
    · rw [f];exact good _ u
    rw [eq _ u,eq _ v]
    exact h.meet _ (sub u) _ (sub v) ne
  have q : insert r L ⊆ insert r (L ∪ G) := insert_subset_insert r subset_union_left
  have t := nineExclusion p hx q (by rw [card_insert_of_notMem nr,lc])
    (by
      intro i mi
      rcases mem_insert.mp mi with a|m
      · rw [a,ar,yc]
      rw [eq _ (mem_union_left _ m),four _ m])
    (by
      intro i mi j mj ne
      rcases mem_insert.mp mi with e|u <;> rcases mem_insert.mp mj with f|v
      · exact (ne (e.trans f.symm)).elim
      · rw [e,ar,eq j (mem_union_left _ v),inter_comm];exact lh _ v
      · rw [f,ar,eq i (mem_union_left _ u)];exact lh _ u
      rw [eq i (mem_union_left _ u),eq j (mem_union_left _ v)]
      exact lin _ u _ v ne)
  have g4 : G.card ≤ 4 := by
    refine le_trans (card_le_card ?_) t
    intro i mi
    exact mem_filter.mpr ⟨mem_insert_of_mem (mem_union_right _ mi),by
      rw [eq i (mem_union_right _ mi)]
      exact (mem_filter.mp (gs mi)).2⟩
  have v : P ⊆ G ∪ H := by
    intro i m
    by_cases e : (B i ∩ Y).card≤2
    · exact mem_union_left _ (mem_filter.mpr ⟨m,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨m,by omega⟩)
  exact ((card_le_card v).trans (card_union_le _ _)).trans (Nat.add_le_add g4 hb)
#print axioms eightAny
end Sharp
