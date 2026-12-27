import Imports
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

structure Pack (X : Finset α) (I : Finset ι) (B : ι → Finset α) : Prop where
  sub : ∀ i ∈ I, B i ⊆ X
  meet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (B i ∩ B j).card ≤ 2

def weight (I : Finset ι) (B : ι → Finset α) := ∑ i ∈ I, (B i).card

def load (I : Finset ι) (B : ι → Finset α) (x : α) := (I.filter (x ∈ B ·)).card
variable {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem sumLoads (s : Finset α) (I : Finset ι) (B : ι → Finset α) :
    ∑ x ∈ s, load I B x = ∑ i ∈ I, (s ∩ B i).card := by
  unfold load
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter]
  congr 1

theorem loadTotal (h : ∀ i ∈ I, B i ⊆ X) :
    ∑ x ∈ X, load I B x = weight I B := by
  rw [sumLoads]
  exact sum_congr rfl fun i hi => by rw [inter_eq_right.mpr (h i hi)]

theorem packDelete (h : Pack X I B) (x : α) :
    Pack (X.erase x) I (fun i => (B i).erase x) := by
  constructor
  · exact fun i hi => erase_subset_erase _ (h.sub i hi)
  · intro i hi j hj hn
    exact (card_le_card (inter_subset_inter (erase_subset _ _) (erase_subset _ _))).trans
      (h.meet i hi j hj hn)

theorem weightErase (x : α) (I : Finset ι) (B : ι → Finset α) :
    weight I (fun i => (B i).erase x) + load I B x = weight I B := by
  unfold weight load
  rw [card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : x ∈ B i
  · simpa [hi] using card_erase_add_one hi
  · simp [hi,erase_eq_of_notMem hi]

theorem countTriples (h : Pack X I B) :
    ∑ i ∈ I, (B i).card.choose 3 ≤ X.card.choose 3 := by
  simp only [← card_powersetCard]
  have dis : (I : Set ι).PairwiseDisjoint (fun i => powersetCard 3 (B i)) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro t ht ht'
    have a := mem_powersetCard.mp ht
    have b := mem_powersetCard.mp ht'
    have := (card_le_card (subset_inter a.1 b.1)).trans (h.meet i hi j hj ne)
    omega
  rw [← card_biUnion dis]
  apply card_le_card
  intro s hs
  obtain ⟨i,hi,hsi⟩ := mem_biUnion.mp hs
  obtain ⟨ha,hb⟩ := mem_powersetCard.mp hsi
  exact mem_powersetCard.mpr ⟨ha.trans (h.sub i hi),hb⟩

theorem smallK (h : Pack X I B) (k : X.card ≤ 9) :
    3 * weight I B ≤ X.card.choose 3 + I.card*8 := by
  unfold weight
  rw [mul_sum]
  refine le_trans ?_ (Nat.add_le_add_right (countTriples h) _)
  rw [← Nat.nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have l := (card_le_card (h.sub i hi)).trans k
  generalize (B i).card = d at *
  interval_cases d <;> decide

theorem grow (h : Pack X I B) {u : ℕ} (hx : 13 ≤ X.card)
    (base : ∀ (s : Finset α) (D : ι → Finset α), Pack s I D → s.card = 13 → weight I D ≤ u) :
    weight I B ≤ u + (X.card-13)*(u/13) := by
  induction X using Finset.strongInductionOn generalizing B with
  | _ X ih =>
    by_cases e : X.card = 13
    · simpa [e] using base X B h e
    have k : X.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,mem,min⟩ := exists_min_image X (load I B) k
    have de := card_erase_of_mem mem
    have he := ih _ (erase_ssubset mem) (packDelete h x) (by omega)
    have lt := weightErase x I B
    have lower : (X.card-1) * load I B x ≤ weight I (fun i => (B i).erase x) := by
      have h' := sum_le_sum min
      rw [sum_const,smul_eq_mul, loadTotal h.sub] at h'
      rw [Nat.sub_mul]
      omega
    have ll : load I B x ≤ u/13 := by
      by_contra! h1
      have eq : X.card - 1 = 13 + ((X.erase x).card - 13) := by omega
      rw [eq,add_mul] at lower
      have := Nat.mul_le_mul_left ((X.erase x).card - 13) (Nat.le_of_lt h1)
      omega
    rw [show X.card-13=(X.erase x).card-13+1 by omega, Nat.add_mul]
    omega
end Z
