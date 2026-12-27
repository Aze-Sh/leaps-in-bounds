import TenHard
open Finset
namespace Sharp
open Z (Pack weight)
set_option maxHeartbeats 1600000
variable {X I : Finset V} {B : V → Finset V}

theorem thin (h : Pack X I B) (hx : X.card=10) (hi : I.card=28) (w : 110 ≤ weight I B)
    {x y} (mx : x ∈ X) (my : y ∈ X) (ne : x≠y)
    (many : 5 ≤ (I.filter (fun i => x ∈ B i ∧ y ∈ B i)).card) :
    weight I B=110 ∧ ∀ i ∈ I, (B i).card<4 → x ∈ B i := by
  have small := tenHard h hx hi w
  let K := I.filter fun i => x ∈ B i ∧ y ∈ B i
  let S : Finset V := {x,y}
  have ss : S ⊆ X := by simp [S,insert_subset_iff,singleton_subset_iff,mx,my]
  have sc : S.card = 2 := by simp [S,ne]
  have ks : K ⊆ I := filter_subset _ _
  have sb (i) (mi : i ∈ K) : S ⊆ B i := by
    simp only [S,insert_subset_iff,singleton_subset_iff]
    exact (mem_filter.mp mi).2
  have dis : (↑K : Set V).PairwiseDisjoint (fun i => B i \ S) := by
    intro i mi j mj ij
    apply disjoint_left.mpr
    intro z zi zj
    have t := (card_le_card (insert_subset (mem_inter.mpr ⟨(mem_sdiff.mp zi).1,(mem_sdiff.mp zj).1⟩)
      (subset_inter (sb _ mi) (sb _ mj)))).trans (h.meet _ (ks mi) _ (ks mj) ij)
    rw [card_insert_of_notMem (mem_sdiff.mp zi).2,sc] at t
    omega
  have c := card_le_card (show K.biUnion (fun i => B i \ S) ⊆ X \ S from
    biUnion_subset.mpr (fun _ mi => sdiff_subset_sdiff (h.sub _ (ks mi)) (Subset.refl _)))
  rw [card_biUnion dis,card_sdiff_of_subset ss,hx,sc] at c
  have et := sum_congr (s₁:=K) rfl (f:=fun i => (B i).card)
    (g:=fun i => (B i \ S).card + 2) (by
      intro i mi
      have u := card_le_card (sb i mi)
      rw [card_sdiff_of_subset (sb i mi)]
      omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at et
  have tot := sum_sdiff (f:=fun i => (B i).card) ks
  have rest (i) (mi : i ∈ I \ K) : (B i).card ≤ 4 := small i (mem_sdiff.mp mi).1
  have cap := sum_le_sum rest
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset ks] at cap
  change 5 ≤ K.card at many
  have le := card_le_card ks
  unfold weight at *
  refine ⟨by omega,?_⟩
  intro i mi lt
  by_contra no
  have m : i ∈ I \ K := mem_sdiff.mpr ⟨mi,fun e => no (mem_filter.mp e).2.1⟩
  have low := sum_lt_sum rest ⟨i,m,lt⟩
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset ks] at low
  omega

theorem payers (h : Pack X I B) (hx : X.card=10) (hi : I.card=28) (w : 110 ≤ weight I B)
    (U : Finset V) (us : U ⊆ X)
    (pair : ∀ x ∈ U, ∃ y ∈ X, x≠y ∧ 5 ≤ (I.filter fun i => x ∈ B i ∧ y ∈ B i).card) :
    2*weight I B + U.card ≤ 224 := by
  have small := tenHard h hx hi w
  have bound := sum_le_sum small
  rw [sum_const,smul_eq_mul,hi] at bound
  change weight I B ≤ 28*4 at bound
  by_cases p : U.card=0
  · omega
  have each (x) (mx : x ∈ U) :
      weight I B=110 ∧ ∀ i ∈ I, (B i).card<4 → x ∈ B i := by
    obtain ⟨y,my,ne,m⟩ := pair x mx
    exact thin h hx hi w (us mx) my ne m
  obtain ⟨x,mx⟩ := card_pos.mp (Nat.pos_of_ne_zero p)
  have e := (each x mx).1
  by_contra! gt
  let D := I.filter fun i => (B i).card<4
  have su (i) (mi : i ∈ D) : U ⊆ B i := fun y my =>
    (each y my).2 i (mem_filter.mp mi).1 (mem_filter.mp mi).2
  have ct : D.card ≤ 1 := by
    apply card_le_one.mpr
    intro i mi j mj
    by_contra ne
    have t := (card_le_card (subset_inter (su _ mi) (su _ mj))).trans
      (h.meet i (mem_filter.mp mi).1 j (mem_filter.mp mj).1 ne)
    omega
  have q := sum_le_sum (s:=I) (f:=fun _ => 4)
    (g:=fun i => (B i).card + if (B i).card<4 then 1 else 0) (by
       intro i mi
       split
       · next a => have := card_le_card (su i (mem_filter.mpr ⟨mi,a⟩));omega
       · omega)
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,hi] at q
  change 28*4 ≤ weight I B + D.card at q
  omega
#print axioms payers
end Sharp
