import Fano
open Finset
namespace Sharp
open Z (Pack weight load)
set_option maxHeartbeats 2000000
variable {X I S T J K : Finset V} {B : V → Finset V} {x : V}

theorem sixPartners (h : Pack X J B) (sc : S.card=6) (tc : T.card=7)
    (dt : Disjoint S T) (mx : x ∈ S) (sub : K ⊆ J) (kc : K.card=6)
    (hit : ∀ i ∈ K, x ∈ B i) (si : ∀ i ∈ K, (B i ∩ S).card=2)
    (tr : ∀ i ∈ K, (B i ∩ T).card=3) : False := by
  have lin : Linear K (fun i => B i ∩ T) := by
    intro i mi j mj ne
    have d : (B i ∩ T) ∩ (B j ∩ T) ⊆ (B i ∩ B j).erase x := by
      intro y my
      obtain ⟨v,u⟩ := mem_inter.mp my
      refine mem_erase.mpr ⟨?_,mem_inter.mpr ⟨(mem_inter.mp v).1,(mem_inter.mp u).1⟩⟩
      rintro rfl
      exact disjoint_left.mp dt mx (mem_inter.mp v).2
    have cap := h.meet i (sub mi) j (sub mj) ne
    have eq := card_erase_add_one (mem_inter.mpr ⟨hit _ mi,hit _ mj⟩)
    exact (card_le_card d).trans (by omega)
  have meet := sixTriples (fun _ _ => inter_subset_right) tc kc tr lin
  have existsMate (i) (mi : i ∈ K) : ∃ a ∈ S.erase x, a ∈ B i := by
    have z := card_erase_add_one (mem_inter.mpr ⟨hit _ mi,mx⟩)
    rw [si _ mi] at z
    obtain ⟨a,ma⟩ := card_pos.mp (show 0 < ((B i ∩ S).erase x).card by omega)
    obtain ⟨u,v⟩ := mem_erase.mp ma
    exact ⟨a,mem_erase.mpr ⟨u,(mem_inter.mp v).2⟩,(mem_inter.mp v).1⟩
  choose! g gg gm using existsMate
  obtain ⟨i,mi,j,mj,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show (S.erase x).card < K.card by rw [card_erase_of_mem mx,sc,kc];decide)
    (f:=g) (fun _ m => gg _ m)
  obtain ⟨y,my⟩ := meet _ mi _ mj ne
  obtain ⟨y1,y2⟩ := mem_inter.mp my
  have ys := (mem_inter.mp y1).2
  have a := mem_erase.mp (gg i mi)
  have b : g i ∈ B j := eq.symm ▸ gm _ mj
  have t : ({x,g i,y} : Finset V) ⊆ B i ∩ B j := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_inter]
    exact ⟨⟨hit _ mi,hit _ mj⟩,⟨gm _ mi,b⟩,(mem_inter.mp y1).1,(mem_inter.mp y2).1⟩
  have u := (card_le_card t).trans (h.meet i (sub mi) j (sub mj) ne)
  have xy : x≠y := fun e => disjoint_left.mp dt mx (e.symm ▸ ys)
  have gy : g i≠y := fun e => disjoint_left.mp dt a.2 (e.symm ▸ ys)
  simp [xy,gy,a.1.symm] at u

theorem shortOnTen (h : Pack X J B) (sc : S.card=6) (tc : T.card=7)
    (dt : Disjoint S T) (mx : x ∈ S) (sub : K ⊆ J) (kc : K.card=9)
    (hit : ∀ i ∈ K, x ∈ B i) (si : ∀ i ∈ K, (B i ∩ S).card=2) :
    ∑ i ∈ K, (B i ∩ T).card ≤ 23 := by
  by_contra! bad
  have p := Z.pairPack (Z.restrictPack h sub) hit T (disjoint_left.mp dt mx)
  rw [tc] at p
  change _ ≤ 21 at p
  have l (i) (_m : i ∈ K) : 2*(B i ∩ T).card ≤ (B i ∩ T).card.choose 2+3 := by
    have r := (card_le_card (show B i ∩ T ⊆ T from inter_subset_right)).trans tc.le
    generalize (B i ∩ T).card=n at r ⊢
    interval_cases n <;> first | decide | omega
  have q := sum_le_sum l
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,kc] at q
  have types (i) (mi : i ∈ K) : (B i ∩ T).card=2 ∨ (B i ∩ T).card=3 := by
    have e : 2*(B i ∩ T).card = (B i ∩ T).card.choose 2+3 := by
      by_contra ne
      have v := sum_lt_sum l ⟨i,mi,lt_of_le_of_ne (l _ mi) ne⟩
      rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,kc] at v
      omega
    have r := (card_le_card (show B i ∩ T ⊆ T from inter_subset_right)).trans tc.le
    generalize (B i ∩ T).card=n at r e ⊢
    revert e;interval_cases n <;> decide
  have a := sum_congr (s₁:=K) rfl (f:=fun i => (B i ∩ T).card)
    (g:=fun i => 2 + if (B i ∩ T).card=3 then 1 else 0) (by intro i mi;have := types i mi;split <;> omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,kc,← card_filter] at a
  exact sixPartners h sc tc dt mx (show K.filter (fun i => (B i ∩ T).card=3) ⊆ J from
    (filter_subset _ _).trans sub) (by omega) (fun i mi => hit i (mem_filter.mp mi).1)
    (fun i mi => si i (mem_filter.mp mi).1) (fun i mi => (mem_filter.mp mi).2)
end Sharp
