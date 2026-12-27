import Independent
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem tenAtLeast115 (h : Pack X I B) (hx : X.card=10) (hi : I.card=29)
    (small : ∀ i ∈ I, (B i).card ≤ 5) (w : 115 ≤ weight I B) : ∀ i ∈ I, (B i).card ≤ 4 := by
  by_cases has : ∃ i ∈ I, (B i).card = 5
  case neg =>
    push Not at has
    intro i mi
    have := has i mi
    have := small i mi
    omega
  exfalso
  obtain ⟨r,hr,sr⟩ := has
  let J := I.erase r
  let S := B r
  let T := X \ S
  have ht : T.card=5 := by unfold T S; rw [card_sdiff_of_subset (h.sub r hr),hx,sr]
  have dt : Disjoint S T := disjoint_sdiff_self_right
  let a i := (B i ∩ S).card
  let b i := (B i ∩ T).card
  have de (i) (mi : i ∈ I) : (B i \ S) = B i ∩ T := by
    ext x
    simp only [T,mem_sdiff,mem_inter]
    exact ⟨fun e => ⟨e.1,h.sub i mi e.1,e.2⟩,fun e => ⟨e.1,e.2.2⟩⟩
  have split (i) (mi : i ∈ I) : (B i).card = b i + a i := by
    have := card_sdiff_add_card_inter (B i) S
    rw [de i mi] at this
    exact this.symm
  have lim (i) (mi : i ∈ J) : a i ≤ 2 := h.meet i (mem_erase.mp mi).2 r hr (mem_erase.mp mi).1
  have main := add_sum_erase I (fun i => (B i).card) hr
  change (B r).card + weight J B = weight I B at main
  have jc : J.card = I.card-1 := card_erase_of_mem hr
  by_cases top : ∃ j ∈ J, b j = 5
  · obtain ⟨j,hj,e⟩ := top
    have sub : T ⊆ B j := by
      have v : B j ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by change T.card ≤ b j; omega)
      exact inter_eq_right.mp v
    have two (i) (m : i ∈ J.erase j) : b i ≤ 2 :=
      (card_le_card (inter_subset_inter (Subset.refl _) sub)).trans
        (h.meet i (mem_erase.mp (mem_erase.mp m).2).2 j (mem_erase.mp hj).2 (mem_erase.mp m).1)
    have bound := twoTwo (restrictPack h (show (J.erase j).filter (fun i => (B i).card = 4) ⊆ I from
      (filter_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _)))) S T sr ht dt
      (by
        intro i mi
        obtain ⟨m,c⟩ := mem_filter.mp mi
        have := split i (mem_erase.mp (mem_erase.mp m).2).2
        have := two i m
        have := lim i (mem_erase.mp m).2
        change a i = 2 ∧ 2 ≤ b i
        omega)
    have q := sum_le_sum (s:=J.erase j) (f:=fun i => (B i).card)
      (g:=fun i => 3 + if (B i).card=4 then 1 else 0) (by
        intro i m
        have := split i (mem_erase.mp (mem_erase.mp m).2).2
        have := two i m
        have := lim i (mem_erase.mp m).2
        split <;> omega)
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hj,← card_filter] at q
    have w := add_sum_erase J (fun i => (B i).card) hj
    have := small j (mem_erase.mp hj).2
    unfold weight at *
    omega
  push Not at top
  have z := twoTwo (restrictPack h ((filter_subset (fun i => a i = 2 ∧ b i ≥ 2) J).trans
    (erase_subset _ _))) S T sr ht dt (fun i mi => (mem_filter.mp mi).2)
  have x : (J.filter (fun i => b i=4)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i mi j mj
    obtain ⟨vi,ci⟩ := mem_filter.mp mi
    obtain ⟨vj,cj⟩ := mem_filter.mp mj
    by_contra ne
    have u := card_le_card (show (B i ∩ T) ∪ (B j ∩ T) ⊆ T from union_subset inter_subset_right inter_subset_right)
    have l := (card_le_card (show (B i ∩ T) ∩ (B j ∩ T) ⊆ B i ∩ B j from
      inter_subset_inter inter_subset_left inter_subset_left)).trans
      (h.meet i (mem_erase.mp vi).2 j (mem_erase.mp vj).2 ne)
    have w := card_union_add_card_inter (B i ∩ T) (B j ∩ T)
    unfold b at *
    omega
  have bud := tripleBudget (restrictPack h (show J ⊆ I from erase_subset _ _)) S 1 2 rfl
  simp only [Nat.choose_one_right,show S.card=5 from sr,show (X \ S).card = 5 from ht] at bud
  have q := sum_le_sum (s:=J) (f:=fun i => 3*(B i).card)
    (g:=fun i => 9 + a i*(B i \ S).card.choose 2 +
      (if a i=2 ∧ b i ≥ 2 then 1 else 0) + 3*(if b i=4 then 1 else 0)) (by
       intro i m
       have mi := (mem_erase.mp m).2
       have la := lim i m
       have lb := top i m
       have ls := small i mi
       rw [split i mi] at ls ⊢
       rw [de i mi]
       change _ ≤ 9 + a i*(b i).choose 2 + _ + _
       have v : b i ≤ 4 := by omega
       generalize a i = l at la ls ⊢
       generalize b i = o at v ls ⊢
       interval_cases l <;> interval_cases o <;> first | decide | omega)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul, ← card_filter] at q
  change ∑ i ∈ J, a i*(B i \ S).card.choose 2 ≤ 50 at bud
  unfold weight at *
  omega
end Z
open Finset Z R2
namespace G30
abbrev M := Mat 30
abbrev V := Fin 30
def low (A : M) (i : V) : Prop := d A i=10 ∧ cost A i=116
instance (A : M) (i : V) : Decidable (low A i) := by unfold low;infer_instance

theorem nearLow {A : M} (f : Free A) {i : V} (l : d A i=10 ∧ 115 ≤ cost A i) (j : V) (ne : j≠i) :
    (row A i ∩ row A j).card ≤ 4 := by
  obtain ⟨a,b⟩ := l
  have q := packRow A f i
  let I := univ.erase i
  let B k := row A i ∩ row A k
  have c : I.card=29 := by simp [I]
  have e : 115 ≤ weight I B := b
  have u (k) (mk : k ∈ I) : (B k).card ≤ 5 := by
    by_contra! bad
    have w := wide q (by change (row A i).card=10 at a;omega) (by change 25 ≤ I.card;omega) mk bad
      (by change d A i - (B k).card ≤ 7;omega)
    have v := card_le_card (q.sub k mk)
    change (B k).card ≤ d A i at v
    change 14*weight I B ≤ 14*(B k).card+(I.card-1)*50+
      3*((B k).card*(d A i-(B k).card).choose 2)+2*(d A i-(B k).card).choose 3 at w
    rw [c,a] at w
    rw [a] at v
    generalize (B k).card=m at w bad v
    interval_cases m <;> norm_num [Nat.choose] at w <;> omega
  have h := tenAtLeast115 q a c u e

  exact h j (mem_erase.mpr ⟨ne,mem_univ _⟩)

theorem eqFour {A : M} (f : Free A) {i : V} (l : low A i) (j : V) (ne : j≠i) :
    (row A i ∩ row A j).card=4 := by
  let I := univ.erase i
  let B k := row A i ∩ row A k
  have c : I.card=29 := by simp [I]
  have e : weight I B=116 := l.2
  have h (k) (mk : k ∈ I) : (B k).card ≤ 4 := nearLow f ⟨l.1,by rw [l.2]; decide⟩ k (mem_erase.mp mk).1
  have mj : j ∈ I := mem_erase.mpr ⟨ne,mem_univ _⟩
  have t := sum_le_card_nsmul (I.erase j) (fun k => (B k).card) 4
    (fun k mk => h k (mem_erase.mp mk).2)
  rw [smul_eq_mul,card_erase_of_mem mj,c] at t
  unfold weight at e
  rw [← add_sum_erase _ _ mj] at e
  exact le_antisymm (h j mj) (by change 4 ≤ (B j).card;omega)

theorem around {A : M} (f : Free A) {i x : V} (l : d A i=10) (m : x ∈ row A i)
    (cross : ∀ y ∈ (row (tr A) x).erase i, (row A i ∩ row A y).card=4) :
    d (tr A) x ≤ 13 ∧ (d (tr A) x=13 → cost (tr A) x ≤ 129) := by
  let X := (row (tr A) x).erase i
  let I := univ.erase x
  let B j := X ∩ row (tr A) j
  let L := (row A i).erase x
  have sub : L ⊆ I := erase_subset_erase _ (subset_univ _)
  have lc : L.card=9 := by unfold L; rw [card_erase_of_mem m,show (row A i).card=10 from l]
  have mx : i ∈ row (tr A) x := by simpa [row,tr] using m
  have xc : X.card+1=d (tr A) x := card_erase_add_one mx
  have h : Pack X I B := rowBound _ (trFree f) _ _ (erase_subset _ _)
  have loads (y) (my : y ∈ X) : load L B y=3 := by
    obtain ⟨ne,inc⟩ := mem_erase.mp my
    have t := cross y my
    have e : L.filter (y ∈ B ·) = (row A i ∩ row A y).erase x := by
      ext z
      simp only [L,B,mem_filter,mem_inter,mem_erase,my,true_and]
      simp [row,tr,and_assoc]
    rw [load,e,card_erase_of_mem (mem_inter.mpr ⟨m,by simpa [row,tr] using inc⟩),t]
  have lin (j) (mj : j ∈ L) (k) (mk : k ∈ L) (ne : j≠k) :
      (B j ∩ B k).card ≤ 1 := by
    let C r := row (tr A) x ∩ row (tr A) r
    have t : (C j ∩ C k).card ≤ 2 := (packRow (tr A) (trFree f) x).meet j (sub mj) k (sub mk) ne
    have inC (r) (mr : r ∈ L) : i ∈ C r :=
      mem_inter.mpr ⟨mx,by simpa [row,tr] using (mem_erase.mp mr).2⟩
    have e : B j ∩ B k = (C j ∩ C k).erase i := by
      ext z;simp only [B,C,X,mem_inter,mem_erase];tauto
    rw [e,card_erase_of_mem (mem_inter.mpr ⟨inC j mj,inC k mk⟩)]
    omega
  have small (j) (mj : j ∈ L) : (B j).card ≤ 4 := by
    have a := sum_le_card_nsmul (L.erase j) (fun k => (B j ∩ B k).card) 1
      (fun k mk => lin j mj k (mem_erase.mp mk).2 (mem_erase.mp mk).1.symm)
    rw [smul_eq_mul,card_erase_of_mem mj,lc] at a
    have s := sum_congr (s₁:=B j) rfl (fun y my => loads y (h.sub j (sub mj) my))
    rw [sumLoads,← add_sum_erase _ _ mj,inter_self,sum_const,smul_eq_mul] at s
    omega
  have t := sum_congr (s₁:=X) rfl loads
  rw [loadTotal (fun j mj => h.sub j (sub mj)),sum_const,smul_eq_mul] at t
  have a := sum_le_card_nsmul L (fun j => (B j).card) 4 small
  rw [smul_eq_mul,lc] at a
  unfold weight at t
  have ax : X.card * 3 ≤ 36 := t ▸ a
  have xx : X.card ≤ 12 := by omega
  refine ⟨by omega,fun k => ?_⟩
  have four (j) (mj : j ∈ L) : (B j).card=4 := by
    have u := sum_le_card_nsmul (L.erase j) (fun k => (B k).card) 4
      (fun k mk => small k (mem_erase.mp mk).2)
    rw [smul_eq_mul,card_erase_of_mem mj,lc] at u
    rw [← add_sum_erase _ _ mj] at t
    have := small j mj
    omega
  have b := nineBudget h (by omega) sub lc four lin
  have ic : I.card=29 := by simp [I]
  have w : weight I B + 9 = cost (tr A) x := by
    rw [← occCost,occ,← add_sum_erase (row (tr A) x) (fun j => (out (tr A) x j).card) mx]
    have r : (out (tr A) x i).card = 9 := lc
    have y : weight I B = occ (tr A) x X := (occWeight _ _ _).symm
    rw [r,y,Nat.add_comm]
    rfl
  omega
end G30
