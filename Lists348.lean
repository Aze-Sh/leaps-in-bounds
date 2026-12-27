import RouteA
import Tally30
open Finset Z R2
namespace Mark
open F5 (Listed Present)
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

def Rows11 : Prop :=
  (∀ s ∈ F5.lev11_4, Packed.route s mixed) ∧ Add 11 F5.h0 k11 ∧ (∀ s ∈ weak, lowTests s = true)
variable {X I : Finset V} {B : V → Finset V}

theorem lists11 (r : Rows11) (h : Pack X I B) (k : X.card=11) (hi : I.card=29)
    (w : weight I B=120) (l : ∀ x ∈ X, 7 ≤ load I B x) : Listed 11 X (I.image B) k11 := by
  have sm := smallOn11 h k hi w l
  by_cases bot : ∀ i ∈ I, 4 ≤ (B i).card
  · obtain ⟨s,cq⟩ := count45 h sm bot
    obtain ⟨sy,inc,ep,eq⟩ := F5.extracted h k
    rw [w,hi] at s cq
    have p4 : (F5.binsOf I B 5).card = 4 := ep.trans (Nat.add_left_cancel (show 4*29 + _ = 4*29+4 from s.symm))
    have q25 : (F5.binsOf I B 4).card = 25 := eq.trans (Nat.add_left_cancel (show 120 + _ = 120+25 from cq))
    obtain ⟨a,ma,p⟩ := Seed.classify sy.p p4
    obtain ⟨v,mv,u⟩ := r.1 _ ma _ _ _ sy.q q25 (Subset.trans subset_union_right inc)
      _ (Subset.trans subset_union_left inc) sy.cross p
    rw [mixed,List.mem_append] at mv
    rcases mv with m|m
    · exact ⟨v,m,u⟩
    exact False.elim (lowReject hi l (r.2.2 _ m) u)
  push Not at bot
  obtain ⟨j,mj,cj⟩ := bot
  let J := I.erase j
  have js : J ⊆ I := erase_subset _ _
  have ec : J.card=28 := by unfold J;rw [card_erase_of_mem mj,hi]
  have hw : (B j).card + weight J B = 120 := (add_sum_erase _ _ mj).trans w
  have pk := restrictPack h js
  have bound := eleven node0_0 pk k (by omega) (fun i mi => sm _ (js mi))
  have et : weight J B=117 := by omega
  obtain ⟨p,q,norm⟩ := topEleven node0_0 pk k ec et
  obtain ⟨sy,inc,ep,eq⟩ := F5.extracted pk k
  have cov (x) (mx : x ∈ X) : ∃ z ∈ F5.binsOf J B 4, x ∈ z := by
    have lx := l x mx
    have u : 6 ≤ (J.filter (x ∈ B ·)).card := by
      unfold load at lx
      unfold J
      rw [filter_erase]
      by_cases hit : j ∈ I.filter (x ∈ B ·)
      · rw [card_erase_of_mem hit];omega
      rw [erase_eq_of_notMem hit];omega
    obtain ⟨i,mi,ne⟩ := exists_mem_notMem_of_card_lt_card (show
      (J.filter fun i => (B i).card=5).card < (J.filter (x ∈ B ·)).card by omega)
    obtain ⟨v,m⟩ := mem_filter.mp mi
    have sz : (B i).card=4 := by
      have := norm i v
      by_contra z
      exact ne (mem_filter.mpr ⟨v,by omega⟩)
    exact ⟨B i,mem_image_of_mem _ (mem_filter.mpr ⟨v,sz⟩),m⟩
  have hit := F5.done11 _ _ _ sy (ep.trans p) (eq.trans q) cov
  exact r.2.1 X I B j h k mj (by omega) (F5.presentMono hit inc)

def Rows12 : Prop :=
  (∀ s ∈ Fast.eleven, Fast.Move 4 18 18 s k12) ∧
  (∀ s ∈ F5.goals12, Add 12 s k12)

theorem lists12 (r : Rows12) (h : Pack X I B) (k : X.card=12) (hi : I.card=29)
    (w : weight I B=127) : Listed 12 X (I.image B) k12 := by
  have sm := small12 h k hi w.ge
  by_cases bot : ∀ i ∈ I, 4 ≤ (B i).card
  · obtain ⟨s,q⟩ := count45 h sm bot
    rw [w,hi] at s q
    have h5 : Fast.blocks (I.image B) 5=11 := by
      rw [Sharp.frequency h (by decide),Sharp.freq]
      exact Nat.add_left_cancel (show 4*29 + _ = 4*29+11 from s.symm)
    have h4 : Fast.blocks (I.image B) 4=18 := by
      rw [Sharp.frequency h (by decide),Sharp.freq]
      exact Nat.add_left_cancel (show 127 + _ = 127+18 from q)
    have d := Sharp.hist h k
    have old := Fast.go d (Fast.star d h5.ge) h5.ge Fast.routeA
    exact Fast.go d old h4.ge r.1
  push Not at bot
  obtain ⟨j,mj,cj⟩ := bot
  let J := I.erase j
  have js : J ⊆ I := erase_subset _ _
  have ec : J.card=28 := by unfold J; rw [card_erase_of_mem mj,hi]
  have hw : (B j).card+weight J B=127 := (add_sum_erase _ _ mj).trans w
  have pk := restrictPack h js
  have bound := tw pk k (by omega) (by omega)
  have eq : weight J B = J.card*4+12 := by omega
  obtain ⟨p,q⟩ := count45 pk (fun i mi => sm _ (js mi)) (bound.2.1 eq ec.ge)
  obtain ⟨sy,inc,ep,eq'⟩ := F5.extracted pk k
  rw [eq,ec] at p q
  have m := F5.done12 _ _ _ sy (ep.trans (Nat.add_left_cancel p.symm))
    (eq'.trans (Nat.add_left_cancel (show 124 + _ = 124+16 from q)))
  have z : Listed 12 X (J.image B) F5.goals12 := by
    rcases m with t|t|t|t|t
    · exact ⟨F5.h1, by simp [F5.goals12],F5.presentMono t inc⟩
    · exact ⟨F5.h2, by simp [F5.goals12],F5.presentMono t inc⟩
    · exact ⟨F5.h3, by simp [F5.goals12],F5.presentMono t inc⟩
    · exact ⟨F5.h4, by simp [F5.goals12],F5.presentMono t inc⟩
    · exact ⟨F5.h5, by simp [F5.goals12],F5.presentMono t inc⟩
  obtain ⟨v,mv,t⟩ := z
  exact r.2 v mv X I B j h k mj (by omega) t
#print axioms lists11
#print axioms lists12
end Mark
