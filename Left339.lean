import Labels339
open Finset Z R2
namespace Span
open F5 (extracted binsOf presentMono)
set_option maxHeartbeats 3100000
structure LeftCases : Prop where
  routes : Sharp.Routes
  first : Limit 11 1 F5.h0
  second : ∀ v ∈ Fast.endList, Limit 12 5 v
  third : ∀ v ∈ F5.goals12, Limit 12 4 v

theorem case117 {X I : Finset F5.V} {B : F5.V → Finset F5.V}
    (h : Pack X I B) (size : X.card=11) (n : I.card=28) (z : weight I B=117)
    (lo : ∀ x ∈ X, 6 ≤ load I B x) : F5.Present 11 X (I.image B) F5.h0 := by
  obtain ⟨p,q,l⟩ := topEleven node0_0 h size n z
  obtain ⟨sys',inF,cp,cq⟩ := extracted h size
  have covered (x) (mx : x ∈ X) : ∃ u ∈ binsOf I B 4, x ∈ u := by
    have g := lo x mx
    obtain ⟨j,mj,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show (I.filter (fun j => (B j).card=5)).card < (I.filter fun j => x ∈ B j).card by
        exact lt_of_eq_of_lt p (Nat.lt_of_succ_le g))
    obtain ⟨v,m⟩ := mem_filter.mp mj
    have sz : (B j).card=4 := by
      have := l j v
      by_contra n4
      exact ne (mem_filter.mpr ⟨v,by omega⟩)
    exact ⟨B j,mem_image_of_mem _ (mem_filter.mpr ⟨v,sz⟩),m⟩
  have v := F5.done11 _ _ _ sys' (cp.trans p) (cq.trans q) covered
  exact presentMono v inF

theorem case124 {S J : Finset F5.V} {R : F5.V → Finset F5.V}
    (h : Pack S J R) (size : S.card=12) (c : J.card=28) (u : weight J R=124) :
    F5.Listed 12 S (J.image R) F5.goals12 := by
  have sm := Sharp.noSix123 h size c (by omega)
  have b := (tw h size (by omega) (by omega)).2.1 (by omega) (by omega)
  obtain ⟨sy,inc,ep,eq⟩ := extracted h size
  have a := sum_congr (s₁:=J) rfl (f:=fun j => (R j).card)
    (g:=fun j => 4+if (R j).card=5 then 1 else 0) (by
      intro j mj;have := sm _ mj;have := b _ mj;split <;> omega)
  have e := sum_congr (s₁:=J) rfl (f:=fun j => (R j).card+(if (R j).card=4 then 1 else 0))
    (g:=fun _ => 5) (by
      intro j mj;have := sm _ mj;have := b _ mj;split <;> omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at a e
  change (∑ j ∈ J, (R j).card) = 124 at u
  rw [u,c] at a e
  have p12 : (J.filter fun i => (R i).card=5).card=12 := by
    exact (show _ = 12 from (Nat.add_left_cancel (show 28*4 + _ = 28*4+12 from a.symm)))
  have q16 : (J.filter fun i => (R i).card=4).card=16 := by
    exact Nat.add_left_cancel (show 124 + _ = 124 + 16 from e)
  have q := F5.done12 _ _ _ sy (ep.trans p12) (eq.trans q16)

  rcases q with t|t|t|t|t
  · exact ⟨F5.h1, by simp [F5.goals12],presentMono t inc⟩
  · exact ⟨F5.h2, by simp [F5.goals12],presentMono t inc⟩
  · exact ⟨F5.h3, by simp [F5.goals12],presentMono t inc⟩
  · exact ⟨F5.h4, by simp [F5.goals12],presentMono t inc⟩
  · exact ⟨F5.h5, by simp [F5.goals12],presentMono t inc⟩

variable {A : Mat30} {i : V}

theorem noLeft11 (c : LeftCases) (f : Free A) (a : Blank A) (m : total A=339)
    (ne : i≠dummy) (k : d A i=11) (w : cost A i=117) (lo : ∀ x ∈ row A i,8 ≤ d (tr A) x) : False := by
  obtain ⟨g,inj⟩ := G30.chooseTag (show (row A i).card ≤ 29 from k.le.trans (by decide))
  obtain ⟨I,B,h,n,z,e,l⟩ := tag f a ne inj
  have q := case117 h ((card_image_of_injOn inj).trans k) n (z.trans w) (by
     intro x mx
     obtain ⟨j,mj,rfl⟩ := mem_image.mp mx
     have := lo _ mj; have := l _ mj;omega)
  rw [e] at q
  have u := c.first A f a i ne k g inj q
  have b := splitMass A i (row A i)
  rw [occCost,m,k,w,show (row A i).card=11 from k] at b
  omega

theorem maxLeft12 (c : LeftCases) (f : Free A) (a : Blank A) (m : total A=339)
    (ne : i≠dummy) (k : d A i=12) : cost A i ≤ 122 := by
  obtain ⟨g,inj⟩ := G30.chooseTag (show (row A i).card ≤ 29 from k.le.trans (by decide))
  obtain ⟨I,B,h,n,z,e,l⟩ := tag f a ne inj
  have size := (card_image_of_injOn inj).trans k
  have v := (tw h size (by omega) (by omega)).1
  have b := splitMass A i (row A i)
  rw [occCost,m,k,show (row A i).card=12 from k] at b
  by_contra! gt
  by_cases eq : cost A i=123
  · obtain ⟨t,mt,p⟩ := Sharp.census c.routes h size n (z.trans eq)
    rw [e] at p
    have u := c.second t mt A f a i ne k g inj p
    omega
  obtain ⟨t,mt,p⟩ := case124 h size n (by omega)
  rw [e] at p
  have u := c.third t mt A f a i ne k g inj p
  omega

theorem startBound (f : Free A) (a : Blank A) (ne : i≠dummy) (k : d A i≤12) :
    15*d A i+cost A i ≤ d A i*(d A i-1)+172 := by
  obtain ⟨g,inj⟩ := G30.chooseTag (show (row A i).card ≤ 29 from k.trans (by decide))
  obtain ⟨I,B,h,n,z,e,l⟩ := tag f a ne inj
  have v := allBounds 29 (by decide) (by decide) _ _ _ h n
  rw [card_image_of_injOn inj,one_mul,one_mul,z] at v
  exact v
#print axioms maxLeft12
#print axioms noLeft11
end Span
