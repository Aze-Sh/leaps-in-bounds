import LowPairs
open Finset Z R2
namespace Best
open Mark (M P)
set_option maxHeartbeats 2300000
variable {X I : Finset F5.V} {B : F5.V → Finset F5.V}

theorem sixUpper (h : Pack X I B) (hx : X.card=13) (hi : I.card=29)
    (w : weight I B=135) (i) (mi : i ∈ I) : (B i).card ≤ 6 := by
  by_contra! gt
  have s := (card_le_card (h.sub i mi)).trans hx.le
  have t := wide h (by omega) (by omega) mi (by omega) (by omega)
  rw [hi,hx,w] at t
  generalize (B i).card=v at s t gt
  interval_cases v <;> norm_num [Nat.choose] at t

theorem meetSix (h : Pack X I B) (hx : X.card=13) (hi : I.card=29)
    (w : weight I B=135) (l : ∀ x ∈ X, load I B x≤12)
    {r i} (mr : r ∈ I) (sr : (B r).card=6) (mi : i ∈ I) (si : (B i).card=6) (ne : r≠i) :
    1 ≤ (B i ∩ B r).card := by
  by_contra! bad
  have e : (B i ∩ B r).card=0 := by omega
  have d : Disjoint (B i) (B r) := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp e)
  have cap (a b) (ma : a ∈ I) (mb : b ∈ I) (ca : (B a).card=6)
    (v : a≠b) (z : (B a ∩ B b).card=0) : (∑ x ∈ B a, load I B x)≤60 := by
    have ib : b ∈ I.erase a := mem_erase.mpr ⟨v.symm,mb⟩
    have t := sum_le_card_nsmul ((I.erase a).erase b) (fun j => (B a ∩ B j).card) 2 (by
      intro j mj
      have f := mem_erase.mp (mem_erase.mp mj).2
      exact h.meet _ ma _ f.2 f.1.symm)
    rw [smul_eq_mul,card_erase_of_mem ib,card_erase_of_mem ma,hi] at t
    rw [Z.sumLoads,← add_sum_erase _ _ ma,← add_sum_erase _ _ ib,inter_self,ca,z]
    omega
  have a := cap i r mi mr si ne.symm e
  have b := cap r i mr mi sr ne (by rw [inter_comm,e])
  have sub := union_subset (h.sub _ mi) (h.sub _ mr)
  have u := sum_le_sum (s:=X \ (B i ∪ B r)) (fun x m => l x (mem_sdiff.mp m).1)
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,card_union_of_disjoint d,si,sr] at u
  have t := sum_sdiff (f:=fun x => load I B x) sub
  rw [sum_union d,loadTotal h.sub,w] at t
  omega
#print axioms meetSix
end Best
