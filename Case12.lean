import Case11
open Finset Z R2
namespace F5
set_option maxHeartbeats 2800000
def NoMixed : Prop := ∀ (X A U W : Finset V) (F : Family),
    X.card=12 → A ⊆ X → U ⊆ X → W ⊆ X → A.card=6 → U.card=4 → W.card=4 →
    (U ∩ A).card=0 → (W ∩ A).card=0 → (W ∩ U).card ≤ 2 →
    fixed 12 5 X F → F.card=10 →
    (∀ v ∈ F, (v ∩ A).card=2 ∧ (v ∩ U).card ≤ 2 ∧ (v ∩ W).card ≤ 2) → False

variable {X : Finset V} {I : Finset V} {B : V → Finset V}

theorem noLarge (cert : NoMixed) (h : Pack X I B) (hx : X.card=12) (hi : I.card=28)
    (wt : weight I B=124) : ∀ i ∈ I, (B i).card ≤ 5 := by
  obtain ⟨r,hr,ma⟩ := exists_max_image I (fun i => (B i).card) (card_pos.mp (by omega))
  by_cases a : (B r).card ≤ 5
  · exact fun i mi => (ma i mi).trans a
  suffices False from this.elim
  have cr := (card_le_card (h.sub r hr)).trans hx.le
  by_cases l : 7 ≤ (B r).card
  · have t := heavy h hx.le (by omega) hr (by omega) (by omega)
    rw [hx,hi] at t
    generalize (B r).card = k at l cr t
    interval_cases k <;> norm_num [Nat.choose] at t <;> omega
  have sr : (B r).card=6 := by omega
  by_cases mx : ∃ j ∈ I.erase r, 5 ≤ (B j \ B r).card
  · obtain ⟨j,hj,uj⟩ := mx
    have jm := (mem_erase.mp hj).2
    have sub : (I.erase r).erase j ⊆ I := (erase_subset _ _).trans (erase_subset _ _)
    have t := special (restrictPack h sub) (h.sub r hr)
      (sdiff_subset_sdiff (h.sub j jm) (Subset.refl _)) sr uj hx (by
        intro i mi
        exact ⟨h.meet i (sub mi) r hr (mem_erase.mp (mem_erase.mp mi).2).1,
          (card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)).trans
            (h.meet i (sub mi) j jm (mem_erase.mp mi).1)⟩)
    rw [card_erase_of_mem hj,card_erase_of_mem hr] at t
    unfold weight at *
    rw [← add_sum_erase _ _ hr,← add_sum_erase _ _ hj] at wt
    have := ma j jm
    omega
  push Not at mx
  let J := I.erase r
  let T := X \ B r
  let A i := (B i ∩ B r).card
  let D i := (B i \ B r).card
  have jc : J.card = 27 := by unfold J;rw [card_erase_of_mem hr,hi]
  have tc : T.card = 6 := by unfold T;rw [card_sdiff_of_subset (h.sub r hr),hx,sr]
  have dd (i) (mi : i ∈ J) : B i \ B r = B i ∩ T := by
    ext x; simp only [T,mem_sdiff,mem_inter]
    exact ⟨fun e => ⟨e.1,h.sub i (mem_erase.mp mi).2 e.1,e.2⟩, fun e => ⟨e.1,e.2.2⟩⟩
  have q := restrictPack h (show J ⊆ I from erase_subset _ _)
  have w : weight I B = 6+weight J B := by
    unfold J weight; rw [← add_sum_erase _ _ hr,sr]
  have typ (i) (mi : i ∈ J) : A i ≤ 2 ∧ D i ≤ 4 :=
    ⟨h.meet i (mem_erase.mp mi).2 r hr (mem_erase.mp mi).1, Nat.le_of_lt_succ (mx i mi)⟩
  let sl i := 32 + 2*(A i*(D i).choose 2) + (D i).choose 3 - 9*(B i).card
  have l := lin q (h.sub r hr) 9 32 2 1 sl (by
    intro i mi
    obtain ⟨v,u⟩ := typ i mi
    change 9*(B i).card+sl i ≤ 32+2*(A i*(D i).choose 2)+1*(D i).choose 3
    unfold sl
    have e : (B i).card = D i + A i := (card_sdiff_add_card_inter _ _).symm
    rw [e]
    generalize A i = y at v ⊢
    generalize D i = z at u ⊢
    interval_cases y <;> interval_cases z <;> decide)
  rw [jc,sr,hx] at l
  norm_num [Nat.choose] at l
  have ww : weight J B = 118 := by omega
  have spec (i) (mi : i ∈ J) :
      (A i=0 ∧ D i=4) ∨ (A i=2 ∧ D i=2) ∨ (A i=2 ∧ D i=3) := by
    obtain ⟨v,u⟩ := typ i mi
    have le : sl i ≤ 2 := (single_le_sum (f:=sl) (fun _ _ => Nat.zero_le _) mi).trans (by omega)
    unfold sl at le
    have e : (B i).card = D i + A i := (card_sdiff_add_card_inter _ _).symm
    rw [e] at le
    generalize A i = y at v le ⊢
    generalize D i = z at u le ⊢
    revert le
    interval_cases y <;> interval_cases z <;> decide
  have s1 : weight J B = 4*J.card+(J.filter fun i => D i=3).card := by
    rw [Nat.mul_comm,← Nat.nsmul_eq_mul,← sum_const,card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i mi
    have := spec i mi
    have e : (B i).card = D i + A i := (card_sdiff_add_card_inter _ _).symm
    split <;> omega
  have j3 : (J.filter fun i => D i=3).card = 10 := by omega
  have au := tripleBudget q (B r) 1 2 rfl
  simp only [Nat.choose_one_right,sr,show (X \ B r).card = 6 from tc] at au
  change ∑ i ∈ J, A i * (D i).choose 2 ≤ 90 at au
  have s2 := sum_le_sum (s:=J)
    (f:=fun i => 2+4*(if D i=3 then 1 else 0))
    (g:=fun i => A i*(D i).choose 2 + 2*(if D i=4 then 1 else 0))
    (by
     intro i mi
     rcases spec i mi with ⟨v,z⟩|⟨v,z⟩|⟨v,z⟩ <;> rw [v,z] <;> decide)
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul] at s2
  have j4 : 1 < (J.filter fun i => D i=4).card := by omega
  obtain ⟨i,mi,j,mj,ij⟩ := one_lt_card.mp j4
  obtain ⟨fi,ci⟩ := mem_filter.mp mi
  obtain ⟨fj,cj⟩ := mem_filter.mp mj

  let K := J.filter fun i => D i=3
  have k3 (y) (my : y ∈ K) : (B y).card=5 ∧ (B y ∩ B r).card=2 := by
    obtain ⟨ly,cy⟩ := mem_filter.mp my
    have g := spec y ly
    have t : (B y).card = D y + A y := (card_sdiff_add_card_inter _ _).symm
    change _ ∧ A y=2
    omega
  have k4 (y) (my : y ∈ J) (e : D y=4) : (B y).card=4 ∧ (B y ∩ B r).card=0 := by
    have g := spec y my
    have t : (B y).card = D y + A y := (card_sdiff_add_card_inter _ _).symm
    change _ ∧ A y=0
    omega
  have m (y) (my : y ∈ K) : y ∈ J := (mem_filter.mp my).1
  obtain ⟨si,ni⟩ := k4 i fi ci
  obtain ⟨sj,nj⟩ := k4 j fj cj
  refine cert X (B r) (B i) (B j) (K.image B) hx (h.sub r hr) (q.sub i fi) (q.sub j fj)
    sr si sj ni nj (q.meet _ fj _ fi ij.symm) ⟨hx,?_,?_⟩ ?_ ?_
  · intro u mu v mv ne
    obtain ⟨x,mx,rfl⟩ := mem_image.mp mu
    obtain ⟨y,my,rfl⟩ := mem_image.mp mv
    exact q.meet x (m _ mx) y (m _ my) (by rintro rfl;contradiction)
  · intro u mu
    obtain ⟨x,mx,rfl⟩ := mem_image.mp mu
    exact ⟨q.sub x (m _ mx),(k3 x mx).1⟩
  · refine (card_image_of_injOn ?_).trans j3
    intro y my z mz eq
    by_contra ne
    have b := q.meet y (m _ my) z (m _ mz) ne
    rw [← eq,inter_self,(k3 y my).1] at b
    omega
  · intro u mu
    obtain ⟨x,mx,rfl⟩ := mem_image.mp mu
    have z := (k3 x mx).1
    exact ⟨(k3 x mx).2,q.meet _ (m _ mx) _ fi (by rintro rfl;omega),
      q.meet _ (m _ mx) _ fj (by rintro rfl;omega)⟩

def Small12 : Prop := ∀ (S : Finset V) (P Q : Family), System S P Q 12 → P.card=12 → Q.card=16 →
    Catalog12 S (P ∪ Q)
theorem case12 (mix : NoMixed) (cert : Small12) (C : AllTables) : Twelve := by
  intro A f _ i _ S sub size deg w
  let J := univ.erase i
  let R j := S ∩ row A j
  have h : Pack S J R := rowBound _ f _ _ sub
  have c : J.card=28 := by simp [J]
  have u : weight J R = 124 := (occWeight _ _ _).symm.trans w
  have sm := noLarge mix h size c u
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
  have p12 : (J.filter fun i => (R i).card=5).card=12 := by omega
  have q16 : (J.filter fun i => (R i).card=4).card=16 := by omega
  have q := cert _ _ _ sy (ep.trans p12) (eq.trans q16)
  apply outside12 C f size
  rcases q with t|t|t|t|t
  · exact Or.inl (presentMono t inc)
  · exact Or.inr (Or.inl (presentMono t inc))
  · exact Or.inr (Or.inr (Or.inl (presentMono t inc)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (presentMono t inc))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (presentMono t inc))))
#print axioms case12
end F5
