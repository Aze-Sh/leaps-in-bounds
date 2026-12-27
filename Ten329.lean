import Donor339

/-!
# Transfers at degrees ten and thirteen in a 29-by-29 matrix

The matrix is represented inside a 30-by-30 matrix with a blank row and
column.  Each degree-thirteen neighbour pays the full shortfall to an
incident line of degree ten and projection weight at least 111.
Every such line has a neighbour of degree thirteen, and the same
degree-thirteen line can afford all of its payments.

The API is `Ten329.bound`, `Ten329.none` and `Ten329.exchange`.
The proof of `fill` adapts the eight-line argument in EightFirst to
the ambient point type and tracks the four points of lower multiplicity.
-/

open Finset Z R2 Span
namespace Ten329

set_option maxHeartbeats 2800000
variable {X I L : Finset Span.V} {B : Span.V → Finset Span.V}

def Linear (L : Finset Span.V) (B : Span.V → Finset Span.V) :=
  ∀ i ∈ L, ∀ j ∈ L, i≠j → (B i ∩ B j).card ≤ 1

/-- A block meeting the added line in three points has size at most five.
The two old lines through the missing point would otherwise partition
three points into pairs. -/
theorem badSmall (h : Pack X I B) (hx : X.card=12) (ls : L ⊆ I)
    (lc : L.card=9) (four : ∀ i ∈ L, (B i).card=4) (lin : Linear L B)
    {r : Span.V} (mr : r∈L) {D : Finset Span.V} (ds : D ⊆ X)
    (inter : (D ∩ B r).card = 3)
    (bd : ∀ j ∈ L, j≠r → (D ∩ B j).card ≤ 2) :
    D.card ≤ 5 := by
  by_contra! big
  have count := (linkCount h hx ls lc four lin).1
  obtain ⟨u,mu,nu⟩ := exists_mem_notMem_of_card_lt_card
    (show (D ∩ B r).card < (B r).card by rw [inter,four r mr]; decide)
  have ud : u∉D := fun e => nu (mem_inter.mpr ⟨e,mu⟩)
  have step (x) (mx : x∈D) (nx : x∉B r) :
      (∃ j ∈ L, j≠r ∧ u∈B j ∧ x∈B j ∧ D.card=6) ∧
      (∀ j ∈ L, x∈B j → (D ∩ B j).card=2) := by
    let J := L.filter (x ∈ B ·)
    have jc : J.card=3 := count x (ds mx)
    have nr (j) (mj : j∈J) : j≠r := by
      rintro rfl
      exact nx (mem_filter.mp mj).2
    have sub : J.biUnion (fun j => B j \ D) ⊆ X \ D :=
      biUnion_subset.mpr fun j mj => sdiff_subset_sdiff (h.sub j (ls (mem_filter.mp mj).1)) (Subset.refl D)
    have dis : (↑J : Set Span.V).PairwiseDisjoint fun i => B i \ D := by
      intro i mi j mj ne
      obtain ⟨li,xi⟩ := mem_filter.mp (show i ∈ J from mi)
      obtain ⟨lj,xj⟩ := mem_filter.mp (show j ∈ J from mj)
      apply disjoint_left.mpr
      intro y yi yj
      have eq := card_le_one.mp (lin i li j lj ne) _ (mem_inter.mpr
        ⟨(mem_sdiff.mp yi).1,(mem_sdiff.mp yj).1⟩) _ (mem_inter.mpr ⟨xi,xj⟩)
      exact (mem_sdiff.mp yi).2 (eq.symm ▸ mx)
    have lo (j) (mj : j∈J) : 2 ≤ (B j \ D).card := by
      have lj := (mem_filter.mp mj).1
      have v := card_sdiff_add_card_inter (B j) D
      rw [inter_comm,four _ lj] at v
      have := bd j lj (nr j mj)
      omega
    have ub := card_le_card sub
    rw [card_biUnion dis,card_sdiff_of_subset ds,hx] at ub
    have lb := sum_le_sum lo
    rw [sum_const,smul_eq_mul,jc] at lb
    have eq := eq_of_subset_of_card_le sub (by
      rw [card_biUnion dis,card_sdiff_of_subset ds,hx]
      omega)
    constructor
    · have mem : u∈J.biUnion (fun j => B j \ D) := by
        rw [eq]
        exact mem_sdiff.mpr ⟨h.sub r (ls mr) mu,ud⟩
      obtain ⟨j,mj,m⟩ := mem_biUnion.mp mem
      exact ⟨j,(mem_filter.mp mj).1,nr _ mj,(mem_sdiff.mp m).1,(mem_filter.mp mj).2,by omega⟩
    · intro j lj xj
      have mj : j∈J := mem_filter.mpr ⟨lj,xj⟩
      have v := card_sdiff_add_card_inter (B j) D
      rw [inter_comm,four _ lj] at v
      have := bd j lj (nr _ mj)
      by_contra bad
      have q := sum_lt_sum lo ⟨j,mj,by omega⟩
      rw [sum_const,smul_eq_mul,jc] at q
      omega
  let K := (L.erase r).filter (u ∈ B ·)
  have ext (j) (mj : j∈K) (x) (m : x∈D ∩ B j) : x∉B r := by
    intro bad
    obtain ⟨a,uj⟩ := mem_filter.mp mj
    obtain ⟨ne,lj⟩ := mem_erase.mp a
    have e := card_le_one.mp (lin j lj r mr ne) x (mem_inter.mpr ⟨(mem_inter.mp m).2,bad⟩)
      u (mem_inter.mpr ⟨uj,mu⟩)
    exact ud (e ▸ (mem_inter.mp m).1)
  have dis : (↑K : Set Span.V).PairwiseDisjoint fun j => D ∩ B j := by
    intro i mi j mj ne
    obtain ⟨a,ui⟩ := mem_filter.mp (show i ∈ K from mi)
    obtain ⟨b,uj⟩ := mem_filter.mp (show j ∈ K from mj)
    apply disjoint_left.mpr
    intro x xi xj
    have e := card_le_one.mp (lin i (mem_erase.mp a).2 j (mem_erase.mp b).2 ne)
      x (mem_inter.mpr ⟨(mem_inter.mp xi).2,(mem_inter.mp xj).2⟩) u (mem_inter.mpr ⟨ui,uj⟩)
    exact ud (e ▸ (mem_inter.mp xi).1)
  have eq : K.biUnion (fun j => D ∩ B j) = D \ B r := by
    ext x
    constructor
    · intro p
      obtain ⟨j,mj,v⟩ := mem_biUnion.mp p
      exact mem_sdiff.mpr ⟨(mem_inter.mp v).1,ext j mj x v⟩
    · intro v
      obtain ⟨mx,nx⟩ := mem_sdiff.mp v
      obtain ⟨j,lj,ne,uj,xj,_⟩ := (step x mx nx).1
      exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,lj⟩,uj⟩,mem_inter.mpr ⟨mx,xj⟩⟩
  have even := sum_congr (s₁:=K) rfl (f:=fun j => (D ∩ B j).card)
    (g:=fun j => 2 * if (D ∩ B j).card=0 then 0 else 1) (by
      intro j mj
      by_cases x0 : (D ∩ B j).card=0
      · simp [x0]
      obtain ⟨x,v⟩ := card_pos.mp (Nat.pos_of_ne_zero x0)
      have e := (step x (mem_inter.mp v).1 (ext j mj x v)).2 j
        (mem_erase.mp (mem_filter.mp mj).1).2 (mem_inter.mp v).2
      simp [e])
  rw [← mul_sum,← card_biUnion dis,eq] at even
  obtain ⟨x,mx⟩ := card_pos.mp (show 0 < (D \ B r).card by
    have := card_sdiff_add_card_inter D (B r);omega)
  obtain ⟨j,mj,ne,_,xj,dc⟩ := (step x (mem_sdiff.mp mx).1 (mem_sdiff.mp mx).2).1
  have := card_sdiff_add_card_inter D (B r)
  omega

theorem maxLoad (h : Pack X I B) (hx : X.card=12) (ls : L ⊆ I)
    (four : ∀ i ∈ L, (B i).card=4) (lin : Linear L B)
    (x : Span.V) (mx : x ∈ X) : load L B x ≤ 3 := by
  let J := L.filter (x ∈ B ·)
  have dis : (↑J : Set Span.V).PairwiseDisjoint (fun i => (B i).erase x) := by
    intro i mi j mj ne
    have p := mem_filter.mp (show i ∈ J from mi)
    have q := mem_filter.mp (show j ∈ J from mj)
    apply disjoint_left.mpr
    intro y yi yj
    exact (mem_erase.mp yi).1 ((card_le_one.mp (lin _ p.1 _ q.1 ne)) y
      (mem_inter.mpr ⟨(mem_erase.mp yi).2,(mem_erase.mp yj).2⟩) x (mem_inter.mpr ⟨p.2,q.2⟩))
  have b := card_le_card (show J.biUnion (fun i => (B i).erase x) ⊆ X.erase x by
    exact biUnion_subset.mpr fun i mi => erase_subset_erase x (h.sub i (ls (mem_filter.mp mi).1)))
  rw [card_biUnion dis, card_erase_of_mem mx,hx] at b
  have q : ∑ i ∈ J, ((B i).erase x).card = J.card*3 := by
    apply sum_eq_card_nsmul
    intro i mi;obtain ⟨fi,gi⟩ := mem_filter.mp mi
    rw [card_erase_of_mem gi,four i fi]
  change J.card ≤ 3
  omega

/-- Complete eight linear four-sets on twelve points to nine.
The added line includes every point that occurred at most twice. -/
theorem fill (h : Pack X I B) (hx : X.card=12) (ls : L ⊆ I)
    (lc : L.card=8) (four : ∀ i ∈ L, (B i).card=4) (lin : Linear L B) :
    ∃ Y ⊆ X, Y.card=4 ∧ (∀ x∈X, load L B x ≤ 2 → x∈Y) ∧ ∀ i ∈ L, (B i ∩ Y).card ≤ 1 := by
  have sm := maxLoad h hx ls four lin
  let slack (x) := 3-load L B x
  have a := sum_congr (s₁:=X) rfl (f:=fun x => slack x + load L B x)
    (g:=fun _ => 3) (fun x m => Nat.sub_add_cancel (sm x m))
  rw [sum_add_distrib,loadTotal (B:=B) (fun _ m => h.sub _ (ls m)),sum_const,hx,smul_eq_mul] at a
  have w : weight L B=L.card*4 := sum_eq_card_nsmul four
  have d : ∑ x ∈ X, slack x = 4 := by omega
  have each (i) (m : i ∈ L) : 1 ≤ ∑ x ∈ B i, slack x := by
    have u := sum_le_card_nsmul (L.erase i) (fun j => (B i ∩ B j).card) 1
      (fun j mj => lin i m j (mem_erase.mp mj).2 (mem_erase.mp mj).1.symm)
    rw [smul_eq_mul,card_erase_of_mem m,lc] at u
    have t := sum_congr (s₁:=B i) rfl (f:=fun x => slack x + load L B x)
      (g:=fun _ => 3) (fun x mx => Nat.sub_add_cancel (sm x (h.sub _ (ls m) mx)))
    rw [sum_add_distrib,sumLoads,← add_sum_erase _ _ m,inter_self,four i m,
        sum_const,smul_eq_mul,four i m] at t
    omega
  have tot : (∑ i ∈ L, ∑ x ∈ B i, slack x) = ∑ x ∈ X, slack x * load L B x := by
    unfold load
    simp only [card_filter,mul_sum,mul_ite,mul_one,mul_zero]
    rw [sum_comm (s:=X)]
    refine sum_congr rfl ?_
    intro i mi
    rw [← sum_filter, show X.filter (fun x => x ∈ B i)=B i by
      rw [filter_mem_eq_inter,inter_eq_right.mpr (h.sub _ (ls mi))]]
  have upper (x) (mx : x ∈ X) : slack x * load L B x ≤ 2*slack x := by
    have l := sm x mx
    unfold slack
    generalize load L B x=t at l ⊢
    interval_cases t <;> decide
  have p := sum_le_sum upper
  rw [← mul_sum,d,← tot] at p
  have exactOne (i) (m : i ∈ L) : (∑ x ∈ B i, slack x)=1 := by
    by_contra ne
    have t := sum_lt_sum each ⟨i,m,lt_of_le_of_ne (each _ m) (Ne.symm ne)⟩
    rw [sum_const,smul_eq_mul,lc] at t
    omega
  have eql (x) (m : x ∈ X) : slack x * load L B x = 2*slack x := by
    by_contra ne
    have u := sum_lt_sum upper ⟨x,m,lt_of_le_of_ne (upper x m) ne⟩
    have v := sum_le_sum each
    rw [← mul_sum,d,← tot] at u
    rw [sum_const,smul_eq_mul,lc] at v
    omega
  let Y := X.filter fun x => load L B x=2
  have eq (x) (m : x ∈ X) : slack x = if load L B x=2 then 1 else 0 := by
    have e := eql x m
    have l := sm x m
    unfold slack at *
    generalize load L B x=t at l e ⊢
    interval_cases t <;> first | decide | omega
  refine ⟨Y,filter_subset _ _,?_,?_,?_⟩
  · rw [sum_congr rfl eq,← card_filter] at d;exact d
  · intro x mx b
    have u := eq x mx
    unfold slack at u
    by_cases p : load L B x=2
    · exact mem_filter.mpr ⟨mx,p⟩
    rw [if_neg p] at u
    omega
  intro i m
  have v := exactOne i m
  rw [sum_congr rfl (fun x mx => eq x (h.sub _ (ls m) mx)),← card_filter] at v
  have e : B i ∩ Y=(B i).filter (fun x => load L B x=2) := by
    ext x
    simp [Y]
    exact fun a => by have := h.sub _ (ls m) a;tauto
  rw [e,v]

/-- The blocks disjoint in index from the nine chosen four-sets have
at most four units of excess in total. -/
theorem joint {P : Finset Span.V} (h : Pack X I B) (hx : X.card=12)
    (ls : L ⊆ I) (lc : L.card=9) (four : ∀ i ∈ L, (B i).card=4) (lin : Linear L B)
    (ps : P ⊆ I) (dis : Disjoint L P) :
    weight P B ≤ P.card*4+4 := by
  have u := nineBudget (restrictPack h (union_subset ls ps)) hx
    subset_union_left lc four lin
  have t : weight L B=L.card*4 := sum_eq_card_nsmul four
  unfold weight at *
  rw [sum_union dis,card_union_of_disjoint dis] at u
  omega

/-- The exceptional triple can be enlarged to a line. At most three
additional blocks then interfere, each contributing at most one unit. -/
theorem fillBound {P : Finset Span.V} (h : Pack X I B) (hx : X.card=12)
    (ls : L ⊆ I) (lc : L.card=9) (lin : Linear L B)
    {r : Span.V} (mr : r∈L) (triple : (B r).card=3)
    (four : ∀ i∈L, i≠r → (B i).card=4) (loads : ∀ x∈X, load L B x ≤ 3)
    (ps : P ⊆ I) (dis : Disjoint L P) :
    weight P B ≤ P.card*4+7 := by
  let E := L.erase r
  have es : E ⊆ L := erase_subset _ _
  have ll (i) (mi : i∈E) : (B i).card=4 :=
    four i (es mi) (mem_erase.mp mi).1
  have ec : E.card=8 := by unfold E;rw [card_erase_of_mem mr,lc]
  obtain ⟨Y,ys,yc,low,cross⟩ := fill h hx (es.trans ls) ec ll
    (fun i mi j mj => lin i (es mi) j (es mj))
  have ry : B r ⊆ Y := by
    intro x mx
    have m := h.sub _ (ls mr) mx
    have a := loads x m
    apply low x m
    have e : E.filter (x ∈ B ·) = (L.filter (x ∈ B ·)).erase r := by
      ext j; simp [E,and_assoc]
    unfold load at a ⊢
    rw [e, card_erase_of_mem (mem_filter.mpr ⟨mr,mx⟩)]
    omega
  let G := P.filter fun i => (B i ∩ Y).card≤2
  let H := P \ G
  have gp : G ⊆ P := filter_subset _ _
  have hp : H ⊆ P := sdiff_subset
  have d := dis.mono_right gp
  have big (i) (mi : i∈H) : 3 ≤ (B i ∩ Y).card := by
    by_contra! bad
    exact (mem_sdiff.mp mi).2 (mem_filter.mpr ⟨hp mi,by omega⟩)
  have ne (i) (mi : i∈P) : i≠r := ne_of_mem_of_not_mem mi (disjoint_left.mp dis mr)
  have hr : r∉H := fun e => ne _ (hp e) rfl
  have hc : H.card≤3 := by
    have c := tripleBudget (restrictPack h
      (show insert r H ⊆ I from insert_subset (ls mr) (hp.trans ps))) Y 3 0 (by decide)
    simp only [Nat.choose_zero_right,mul_one,yc] at c
    have t := sum_le_sum (s:=insert r H) (f:=fun _ => 1)
      (g:=fun i => (B i ∩ Y).card.choose 3) (by
        intro i mi
        apply Nat.choose_pos
        rcases mem_insert.mp mi with e|m
        · rw [e,inter_eq_left.mpr ry,triple]
        exact big _ m)
    rw [sum_const,smul_eq_mul,mul_one,card_insert_of_notMem hr] at t
    have : Nat.choose 4 3 = 4 := by decide
    omega
  let A (i : Span.V) := if i=r then Y else B i
  have ar : A r=Y := if_pos rfl
  have ea (i) (mi : i∈E) : A i=B i := if_neg (mem_erase.mp mi).1
  have eg (i) (mi : i∈G) : A i=B i := if_neg (ne i (gp mi))
  have al (i) (mi : i∈L) : (A i).card=4 := by
    by_cases e : i=r
    · rw [e,ar,yc]
    rw [show A i=B i from if_neg e,four _ mi e]
  have ln : Linear L A := by
    intro i mi j mj u
    by_cases v : i=r
    · have m : j∈E := mem_erase.mpr ⟨by rintro e;exact u (v.trans e.symm),mj⟩
      rw [v,ar,ea _ m,inter_comm]
      exact cross _ m
    by_cases w : j=r
    · have m : i∈E := mem_erase.mpr ⟨v,mi⟩
      rw [w,ar,ea _ m]
      exact cross _ m
    rw [show A i=B i from if_neg v,show A j=B j from if_neg w]
    exact lin _ mi _ mj u
  have sub := union_subset ls (gp.trans ps)
  have packed : Pack X (L ∪ G) A := by
    constructor
    · intro i mi
      by_cases v : i=r
      · rw [v,ar]; exact ys
      rw [show A i=B i from if_neg v]
      exact h.sub i (sub mi)
    have hit (i) (mi : i∈L ∪ G) (ni : i≠r) : (A i ∩ A r).card≤2 := by
      rw [show A i=B i from if_neg ni,ar]
      rcases mem_union.mp mi with m|m
      · exact (cross i (mem_erase.mpr ⟨ni,m⟩)).trans (by decide)
      exact (mem_filter.mp m).2
    intro i mi j mj u
    by_cases v : i=r
    · rw [v,inter_comm];exact hit _ mj (by rintro e;exact u (v.trans e.symm))
    by_cases w : j=r
    · rw [w];exact hit _ mi v
    rw [show A i=B i from if_neg v,show A j=B j from if_neg w]
    exact h.meet _ (sub mi) _ (sub mj) u
  have good := joint packed hx subset_union_left lc al ln subset_union_right d
  have eq : weight G A = weight G B := sum_congr rfl (by
    intro j mj; rw [eg j mj])
  rw [eq] at good
  have small (i) (mi : i∈H) : (B i).card ≤ 5 := by
    have mx : i∈I := ps (hp mi)
    have cut : (B i ∩ Y).card = 3 := by
      have z := big i mi
      have up : (B i ∩ Y).card≤4 := by rw [← yc];exact card_le_card inter_subset_right
      by_contra bad
      have sub' : Y ⊆ B i := inter_eq_right.mp
        (eq_of_subset_of_card_le inter_subset_right (by omega))
      have t := h.meet _ mx _ (ls mr) (ne i (hp mi))
      rw [inter_eq_right.mpr (ry.trans sub'),triple] at t
      omega
    apply badSmall packed hx subset_union_left lc al ln mr (h.sub _ mx) (by rw [ar,cut])
    intro j mj e
    rw [show A j=B j from if_neg e]
    exact h.meet _ mx _ (ls mj) (ne_of_mem_of_not_mem (hp mi) (disjoint_left.mp dis mj))
  have b := sum_le_card_nsmul H (fun i => (B i).card) 5 small
  rw [smul_eq_mul] at b
  have eq2 : weight H B+weight G B=weight P B := sum_sdiff gp
  have sz : H.card+G.card=P.card := card_sdiff_add_card_eq_card gp
  unfold weight at *
  omega

theorem localDeficit {D : Finset Span.V} (loads : ∀ x ∈ X, load L B x ≤ 3)
    (sub : D ⊆ X) (w : 3 * X.card ≤ (∑ x ∈ X, load L B x)+1) :
    3*D.card ≤ (∑ x ∈ D, load L B x)+1 := by
  have rest := sum_le_card_nsmul (X \ D) (fun x => load L B x) 3
    (fun i mi => loads _ (mem_sdiff.mp mi).1)
  rw [smul_eq_mul] at rest
  have sz := card_sdiff_add_card_eq_card sub
  rw [← sum_sdiff sub (f:=fun x => load L B x)] at w
  omega

theorem restore {e : ℕ} (ls : L ⊆ I)
    (u : ∀ i∈L, (B i).card≤4)
    (b : weight (I.filter fun i => 5≤(B i).card) B ≤
        (I.filter fun i => 5≤(B i).card).card*4+e) :
    weight (I \ L) B ≤ (I \ L).card*4+e := by
  let H := I.filter fun i => 5≤(B i).card
  have hh : H ⊆ I \ L := by
    intro i mi
    obtain ⟨v,t⟩ := mem_filter.mp mi
    exact mem_sdiff.mpr ⟨v,fun q => by have := u i q;omega⟩
  have low := sum_le_card_nsmul ((I \ L) \ H) (fun i => (B i).card) 4 (by
    intro i mi
    have n := (mem_sdiff.mp mi).2
    have m := (mem_sdiff.mp (mem_sdiff.mp mi).1).1
    by_contra! bg
    exact n (mem_filter.mpr ⟨m,bg⟩))
  rw [smul_eq_mul] at low
  have t := card_sdiff_add_card_eq_card hh
  change weight H B ≤ H.card*4+e at b
  unfold weight at *
  rw [← sum_sdiff hh]
  omega

/-- The deficit e is zero or one. The last two inequalities bound respectively
the extra heavy blocks and the number of four-sets on the chosen nine indices. -/
theorem linkBound (h : Pack X I B) (hi : I.card=28) (ls : L⊆I)
    (lc : L.card=9) (lin : Linear L B) (loads : ∀ x∈X, load L B x ≤ 3)
    {e : ℕ} (el : e≤1) (w : 3*X.card=weight L B+e) :
    X.card≤12 ∧ (X.card=12 →
      weight I B ≤ 116+2*e ∧ (I.filter fun i => 5≤(B i).card).card≤4+3*e ∧
      (L.filter fun i => (B i).card=4).card+e=9) := by
  have t : (∑ x∈X, load L B x) = weight L B := loadTotal (fun j mj => h.sub _ (ls mj))
  have small (j) (mj : j ∈ L) : (B j).card ≤ 4 := by
    have a := sum_le_card_nsmul (L.erase j) (fun k => (B j ∩ B k).card) 1
      (fun k mk => lin j mj k (mem_erase.mp mk).2 (mem_erase.mp mk).1.symm)
    rw [smul_eq_mul,card_erase_of_mem mj,lc] at a
    have s := localDeficit loads (h.sub _ (ls mj)) (by omega)
    rw [sumLoads,← add_sum_erase _ _ mj,inter_self] at s
    omega
  have v := sum_le_card_nsmul L (fun j => (B j).card) 4 small
  rw [smul_eq_mul,lc] at v
  change weight L B ≤ 9*4 at v
  refine ⟨by omega,fun hx => ?_⟩
  let H := I.filter fun i => 5≤(B i).card
  have hs : H ⊆ I := filter_subset _ _
  have d : Disjoint L H := disjoint_left.mpr (by
    intro j mj m
    have := (mem_filter.mp m).2
    have := small j mj
    omega)
  have low : H.card*5 ≤ weight H B := by
    have b := sum_le_sum (s:=H) (f:=fun _ => 5) (g:=fun j => (B j).card)
      (fun _ m => (mem_filter.mp m).2)
    rw [sum_const,smul_eq_mul] at b
    exact b
  have eq : weight (I \ L) B+weight L B=weight I B := sum_sdiff ls
  have sz := card_sdiff_add_card_eq_card ls
  by_cases ne : ∀ i∈L, (B i).card=4
  · have b := joint h hx ls lc ne lin hs d
    have r := restore ls small b
    have wt : weight L B=L.card*4 := sum_eq_card_nsmul ne
    have a : (L.filter fun i => (B i).card=4)=L := filter_true_of_mem ne
    rw [a]
    change _ ∧ H.card≤_ ∧ _
    omega
  push Not at ne
  obtain ⟨i,mi,q⟩ := ne
  have upper := sum_le_card_nsmul (L.erase i) (fun k => (B k).card) 4
    (fun k mk => small k (mem_erase.mp mk).2)
  rw [smul_eq_mul,card_erase_of_mem mi,lc] at upper
  have add : (B i).card + ∑ j ∈ L.erase i, (B j).card = weight L B :=
    add_sum_erase L (fun j => (B j).card) mi
  have tr : (B i).card=3 := by have := small i mi;omega
  have four (j) (mj : j∈L) (u : j≠i) : (B j).card=4 := by
    by_contra bad
    have b := sum_lt_sum (s:=L.erase i) (f:=fun k => (B k).card) (g:=fun _ => 4)
      (fun k mk => small k (mem_erase.mp mk).2)
      ⟨j,mem_erase.mpr ⟨u,mj⟩,lt_of_le_of_ne (small j mj) bad⟩
    rw [sum_const,smul_eq_mul,card_erase_of_mem mi,lc] at b
    omega
  have b := fillBound h hx ls lc lin mi tr four loads hs d
  have r := restore ls small b
  have a : (L.filter fun i => (B i).card=4) = L.erase i := by
    ext j
    by_cases u : j=i
    · simp [u,tr]
    rw [mem_filter,mem_erase]
    exact ⟨fun m => ⟨u,m.1⟩,fun m => ⟨m.2,four _ m.2 u⟩⟩
  rw [a,card_erase_of_mem mi]
  change _ ∧ H.card≤_ ∧ _
  omega

def wants (A : Mat30) (r : Span.V) : Prop := d A r=10 ∧ 111≤cost A r
instance (A : Mat30) (r : Span.V) : Decidable (wants A r) := by unfold wants;infer_instance
def stars (A : Mat30) (c : Span.V) := (source c).filter fun j => 5≤(row A c ∩ row A j).card
variable {A : Mat30} {r c : Span.V}

theorem live (a : Blank A) (w : wants A r) : r≠dummy := by
  have t : (row A r).card=10 := w.1
  intro e
  rw [e,show row A dummy=∅ from a,card_empty] at t
  omega

theorem rowFacts (f : Free A) (a : Blank A) (w : wants A r) :
    cost A r≤112 ∧
    ∀ j ∈ source r, (row A r ∩ row A j).card≤4 := by
  obtain ⟨g,inj⟩ := G30.chooseTag (show (row A r).card ≤ 29 from w.1.le.trans (by decide))
  obtain ⟨J,C,h,jc,wt,e,_⟩ := tag f a (live a w) inj
  have sm := Sharp.tenHard h ((card_image_of_injOn inj).trans w.1) jc
    (by have := w.2;omega)
  have up := sum_le_card_nsmul J (fun j => (C j).card) 4 sm
  rw [smul_eq_mul,jc] at up
  unfold weight at wt
  refine ⟨by omega,?_⟩
  intro j js
  have t : (row A r ∩ row A j).image g ∈ J.image C := by
    rw [e]
    exact mem_image.mpr ⟨j,js,rfl⟩
  obtain ⟨u,mu,ex⟩ := mem_image.mp t
  rw [← card_image_of_injOn (inj.mono (show (↑(row A r ∩ row A j) : Set Span.V) ⊆ ↑(row A r) from inter_subset_left)),← ex]
  exact sm _ mu

/-- Look through a neighbour of a degree-ten line of projection weight
at least 111. At degree thirteen of the neighbour, the bounds on its
projection weight, heavy-block count and marked heavy blocks are simultaneous. -/
theorem starBound (f : Free A) (a : Blank A) (t : Blank (tr A))
    (w : wants A r) (m : c∈row A r) :
    d (tr A) c≤13 ∧ (d (tr A) c=13 →
      ∃ e : ℕ, e≤1 ∧ cost A r+e≤112 ∧ cost (tr A) c≤125+2*e ∧
      (stars (tr A) c).card ≤ 13+2*e ∧
      9 ≤ (stars (tr A) c ∩ (row A r).erase c).card+e) := by
  have cr : r ∈ row (tr A) c := by simpa [row,tr] using m
  let U := row (tr A) c
  let X := U.erase r
  let I := source c
  let B j := X ∩ row (tr A) j
  let L := (row A r).erase c
  let Q j := U ∩ row (tr A) j
  have cm : c≠dummy := ne_of_mem_of_not_mem m (noDummy t r)
  have ls : L ⊆ I := fun j mj =>
    mem_erase.mpr ⟨ne_of_mem_of_not_mem (mem_erase.mp mj).2 (noDummy t r),
      mem_erase.mpr ⟨(mem_erase.mp mj).1,mem_univ _⟩⟩
  have xs : X ⊆ source r := fun j mj =>
    mem_erase.mpr ⟨ne_of_mem_of_not_mem (mem_erase.mp mj).2 (noDummy a _),
      mem_erase.mpr ⟨(mem_erase.mp mj).1,mem_univ _⟩⟩
  have lc : L.card=9 := by unfold L; rw [card_erase_of_mem m,show (row A r).card=10 from w.1]
  have xc : X.card+1=d (tr A) c := card_erase_add_one cr
  have pc : Pack U I Q := restrictPack (packRow (tr A) (trFree f) c) (erase_subset _ _)
  have h : Pack X I B := restrictPack (rowBound _ (trFree f) _ _ (erase_subset r U)) (erase_subset _ _)
  have be (j) : B j=(Q j).erase r := by ext x; simp [B,X,Q,and_assoc]
  have req (j) (mj : j∈L) : r∈Q j :=
    mem_inter.mpr ⟨cr,by simpa [tr,row] using (mem_erase.mp mj).2⟩
  have gain (j) (mj : j∈L) : (Q j).card=(B j).card+1 := by
    rw [be];exact (card_erase_add_one (req j mj)).symm
  have lin : Linear L B := by
    intro j mj k mk ne
    have u := pc.meet j (ls mj) k (ls mk) ne
    have b : B j ∩ B k = (Q j ∩ Q k).erase r := by
      ext z;simp only [be,mem_inter,mem_erase];tauto
    rw [b,card_erase_of_mem (mem_inter.mpr ⟨req _ mj,req _ mk⟩)]
    omega
  have load_eq (y) (my : y∈X) : load L B y+1=(row A r ∩ row A y).card := by
    have u : L.filter (y ∈ B ·) = (row A r ∩ row A y).erase c := by
      ext z
      simp only [L,B,mem_filter,mem_inter,mem_erase,my,true_and]
      simp [row,tr,and_assoc]
    rw [load,u]
    exact card_erase_add_one (mem_inter.mpr ⟨m,by simpa [U,tr,row] using (mem_erase.mp my).2⟩)
  obtain ⟨_,small⟩ := rowFacts f a w
  have loads (y) (my : y∈X) : load L B y≤3 := by
    have := load_eq y my
    have := small _ (xs my)
    omega
  let loss y := 4-(row A r ∩ row A y).card
  have lost : (∑ y∈source r, loss y) + cost A r=112 := by
    have v := sum_congr (s₁:=source r) rfl (f:=fun y => loss y+(row A r ∩ row A y).card)
      (g:=fun _ => 4) (fun y my => Nat.sub_add_cancel (small y my))
    rw [sum_add_distrib,sum_const,smul_eq_mul,nrows (live a w)] at v
    unfold cost weight
    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨(live a w).symm,mem_univ _⟩ :
      dummy ∈ univ.erase r)]
    simp only [show row A dummy=∅ from a,inter_empty,card_empty,zero_add]
    exact v
  let e := ∑ y∈X, loss y
  have cb : cost A r + e ≤112 := by
    have u := sum_le_sum_of_subset_of_nonneg (f:=loss) xs (fun _ _ _ => Nat.zero_le _)
    exact (Nat.add_le_add_left u (cost A r)).trans_eq ((Nat.add_comm _ _).trans lost)
  have el : e≤1 := by have := w.2; omega
  have wt : 3*X.card=weight L B+e := by
    have q := sum_congr (s₁:=X) rfl (f:=fun y => load L B y+loss y) (g:=fun _ => 3)
      (by intro y my;have := load_eq y my;have := small _ (xs my);unfold loss;omega)
    rw [sum_add_distrib,loadTotal (fun j mj => h.sub _ (ls mj)),sum_const,smul_eq_mul,mul_comm] at q
    exact q.symm
  obtain ⟨cap,bud⟩ := linkBound h (nrows cm) ls lc lin loads el wt
  refine ⟨by omega,fun high => ?_⟩
  obtain ⟨weightCap,pCap,qCap⟩ := bud (by omega)
  have cn : weight I B+9=cost (tr A) c := by
    have del : weight (univ.erase c) B=weight I B := by
      unfold weight
      rw [← add_sum_erase _ _ (mem_erase.mpr ⟨cm.symm,mem_univ _⟩ : dummy ∈ univ.erase c),
        show B dummy=∅ by simp [B,show row (tr A) dummy=∅ from t],card_empty,Nat.zero_add]
      rfl
    rw [← del,← occCost,occ,← add_sum_erase (row (tr A) c) (fun j => (out (tr A) c j).card) cr]
    have d : (out (tr A) c r).card=9 := lc
    have y : weight (univ.erase c) B=occ (tr A) c X := (occWeight _ _ _).symm
    rw [d,y,Nat.add_comm]
    rfl
  let F := stars (tr A) c
  let Q4 := L.filter fun j => (B j).card=4
  let P := I.filter fun j => 5≤(B j).card
  have wf : F ⊆ Q4 ∪ P := by
    intro j mj
    obtain ⟨mI,mQ⟩ := mem_filter.mp (show j∈I.filter (fun j => 5≤(Q j).card) from mj)
    by_cases v : 5≤(B j).card
    · exact mem_union_right _ (mem_filter.mpr ⟨mI,v⟩)
    have u : r∈Q j := by
      by_contra no
      have hh := be j
      rw [erase_eq_of_notMem no] at hh
      rw [hh] at v
      exact v mQ
    have l : j∈L := mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp mI).2).1,
      by simpa [row,tr] using (mem_inter.mp u).2⟩
    have := gain j l
    exact mem_union_left _ (mem_filter.mpr ⟨l,by omega⟩)
  have op : Q4 ⊆ F ∩ L := by
    intro j mj
    obtain ⟨l,q⟩ := mem_filter.mp mj
    have g : 5≤(Q j).card := by have := gain j l;omega
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨ls l,g⟩,l⟩
  have up := (card_le_card wf).trans (card_union_le Q4 P)
  have lo := card_le_card op
  change P.card ≤ _ at pCap
  change Q4.card + e = _ at qCap
  change ∃ e : ℕ, e≤1 ∧ cost A r+e≤112 ∧ cost (tr A) c≤125+2*e ∧
      F.card ≤ 13+2*e ∧ 9 ≤ (F ∩ L).card+e
  exact ⟨e,el,cb,by omega,by omega,by omega⟩

/-- Among at most fifteen heavy blocks, four recipients would contribute
at least nineteen pairs of occurrences. Pairwise overlaps allow only eighteen. -/
theorem few (fs : X.card ≤ 15) (sub : ∀ r∈I, B r ⊆ X)
    (size : ∀ r∈I, 8 ≤ (B r).card)
    (pair : ∀ r∈I, ∀ s∈I, r≠s → (B r ∩ B s).card ≤3) :
    I.card ≤ 3 := by
  by_contra! more
  obtain ⟨J,ji,jc⟩ := exists_subset_card_eq (show 4 ≤ I.card by omega)
  have upper (r) (mr : r∈J) : (∑ x∈B r, load J B x) ≤ (B r).card+9 := by
    have b := sum_le_card_nsmul (J.erase r) (fun s => (B r ∩ B s).card) 3
      (fun s ms => pair r (ji mr) s (ji (mem_erase.mp ms).2) (mem_erase.mp ms).1.symm)
    rw [smul_eq_mul,card_erase_of_mem mr,jc] at b
    rw [sumLoads,← add_sum_erase _ _ mr,inter_self]
    omega
  have sq : (∑ i ∈ J, ∑ x ∈ B i, load J B x) = ∑ x ∈ X, load J B x * load J B x := by
    let g x := load J B x
    change _ = ∑ x ∈ X, g x * (J.filter (x ∈ B ·)).card
    simp only [card_filter,mul_sum,mul_ite,mul_one,mul_zero]
    rw [sum_comm (s:=X)]
    refine sum_congr rfl ?_
    intro i mi
    rw [← sum_filter, show X.filter (fun x => x ∈ B i)=B i by
      rw [filter_mem_eq_inter,inter_eq_right.mpr (sub _ (ji mi))]]
  have low (x) (_ : x∈X) : 5*load J B x ≤ load J B x * load J B x +6 := by
    have cap : load J B x ≤4 := (card_le_card (filter_subset _ _)).trans jc.le
    generalize load J B x=u at *
    interval_cases u <;> decide
  have lo := sum_le_sum low
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← sq,
      loadTotal (fun j mj => sub j (ji mj))] at lo
  have hi := sum_le_sum upper
  rw [sum_add_distrib,sum_const,smul_eq_mul,jc] at hi
  have a := sum_le_sum (s:=J) (f:=fun _ => 8) (g:=fun r => (B r).card)
    (fun r mr => size r (ji mr))
  rw [sum_const,smul_eq_mul,jc] at a
  unfold weight at lo
  omega

variable {i : Span.V}

def coin (A : Mat30) (i x : Span.V) : ℕ :=
  if d A i=13 ∧ wants (tr A) x then cost (tr A) x-110 else 0

def send (A : Mat30) (i : Span.V) := ∑ x ∈ row A i, coin A i x
def recv (A : Mat30) (i : Span.V) := ∑ x ∈ row A i, coin (tr A) x i

/-- The total received in one part equals the total sent in the opposite part. -/
theorem exchange (A : Mat30) : ∑ i, recv A i = ∑ j, send (tr A) j := by
  unfold recv send row
  simp_rw [sum_filter]
  rw [sum_comm]
  rfl

/-- Only degree-thirteen lines send these transfers. -/
theorem none (A : Mat30) (i : Span.V) (ne : d A i≠13) : send A i=0 := by
  unfold send
  apply sum_eq_zero
  intro x _
  simp [coin,ne]

/-- A line of degree ten with a positive shortfall has at least one donor. -/
theorem enough (f : Free A) (a : Blank A) (t : Blank (tr A))
    (w : wants A i) : cost A i ≤ 110+recv A i := by
  obtain ⟨x,mx,high⟩ : ∃ x ∈ row A i, 13 ≤ d (tr A) x := by
    by_contra! no
    have q := sum_le_card_nsmul (row A i) (fun x => (out A i x).card) 11 (by
      intro x mx
      have b : (out A i x).card+1=d (tr A) x :=
        card_erase_add_one (show i ∈ row (tr A) x by simpa [row,tr] using mx)
      have := no _ mx
      omega)
    rw [smul_eq_mul,show (row A i).card=10 from w.1] at q
    change occ A i (row A i) ≤ 10*11 at q
    rw [occCost] at q
    have := w.2
    omega
  have e := le_antisymm (starBound f a t w mx).1 high
  have b := single_le_sum (f:=fun x => coin (tr A) x i) (fun _ _ => Nat.zero_le _) mx
  change coin (tr A) x i ≤ recv A i at b
  rw [show coin (tr A) x i = cost A i-110 by simp [coin,show tr (tr A)=A by rfl,w,e]] at b
  omega

/-- Every donor can make all of its transfers. -/
theorem pay (f : Free A) (a : Blank A) (t : Blank (tr A))
    (k : d A i=13) : cost A i+send A i≤131 := by
  have ne : i≠dummy := by
    have u : (row A i).card = 13 := k
    intro e
    rw [e,show row A dummy=∅ from a,card_empty] at u
    omega
  let P := (row A i).filter (wants (tr A))
  let F := stars A i
  let B (x : Span.V) := F ∩ (row (tr A) x).erase i
  have sendEq : send A i = ∑ x ∈ P, (cost (tr A) x-110) := by
    simp [send,coin,k,P,sum_filter]
  rw [sendEq]
  by_cases empty : P=∅
  · have u := Span.large f a ne (show 13≤d A i from k.ge)
    rw [empty,sum_empty];omega
  have each (x) (mx : x∈P) :
      ∃ e : ℕ, e≤1 ∧ cost (tr A) x+e≤112 ∧ cost A i≤125+2*e ∧
      F.card ≤ 13+2*e ∧ 9 ≤ (B x).card+e := by
    obtain ⟨inc,w⟩ := mem_filter.mp mx
    exact (starBound (trFree f) t a w (show i∈row (tr A) x by simpa [tr,row] using inc)).2 k
  have pair (x) (mx : x∈P) (y) (my : y∈P) (u : x≠y) :
      (B x ∩ B y).card ≤ 3 := by
    obtain ⟨vx,wx⟩ := mem_filter.mp mx
    obtain ⟨vy,wy⟩ := mem_filter.mp my
    have v : y∈source x :=
      mem_erase.mpr ⟨live t wy,mem_erase.mpr ⟨u.symm,mem_univ _⟩⟩
    have h := (rowFacts (trFree f) t wx).2 _ v
    have sub : B x ∩ B y ⊆ (row (tr A) x ∩ row (tr A) y).erase i := by
      intro j mj
      obtain ⟨p,q⟩ := mem_inter.mp mj
      obtain ⟨ni,mx⟩ := mem_erase.mp (mem_inter.mp p).2
      exact mem_erase.mpr ⟨ni,mem_inter.mpr ⟨mx,(mem_erase.mp (mem_inter.mp q).2).2⟩⟩
    have b := card_le_card sub
    rw [card_erase_of_mem (mem_inter.mpr ⟨by simpa [row,tr] using vx,by simpa [row,tr] using vy⟩)] at b
    omega
  have sub (x) (_ : x∈P) : B x ⊆ F := inter_subset_left
  have size (x) (mx : x∈P) : 8 ≤ (B x).card := by
    obtain ⟨e,el,_,_,_,lo⟩ := each x mx
    omega
  by_cases one : ∀ x∈P, cost (tr A) x≤111
  · obtain ⟨x,mx⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨e,el,_,u,s,_⟩ := each x mx
    have n := few (show F.card ≤ 15 by omega) sub size pair
    have b := sum_le_card_nsmul P (fun x => cost (tr A) x-110) 1 (by
      intro y my
      have := one y my
      omega)
    rw [smul_eq_mul] at b
    omega
  push Not at one
  obtain ⟨x,mx,big⟩ := one
  obtain ⟨e,el,hi,up,b,lo⟩ := each x mx
  have sing : P = {x} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨mx,fun y my => ?_⟩
    by_contra ny
    have v := pair x mx y my (Ne.symm ny)
    have z := card_le_card (union_subset (sub x mx) (sub y my))
    have w := size y my
    have eq := card_union_add_card_inter (B x) (B y)
    omega
  rw [sing,sum_singleton]
  omega

/-- After the transfers, both relevant degrees satisfy the target inequality. -/
theorem bound (f : Free A) (b : Blank A) (t : Blank (tr A))
    (k : d A i=10 ∨ d A i=13) :
    15*d A i + cost A i + send A i ≤ d A i*(d A i-1)+170+recv A i := by
  rcases k with k|k
  · rw [none _ _ (by omega),k]
    by_cases h : 111≤cost A i
    · have := enough f b t (show wants A i from ⟨k,h⟩)
      omega
    omega
  have := pay f b t k
  rw [k];omega
#print axioms Ten329.bound
#print axioms Ten329.exchange
#print axioms Ten329.none

end Ten329
