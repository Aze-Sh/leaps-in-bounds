import Lower28
open Finset Z R2
namespace G28
open Pass28 (Cases Move Data go stop)
open F5 (Bucket Family Listed Present)
open Fast (blocks)
open Sharp (frequency freq)
set_option maxHeartbeats 4500000
set_option maxRecDepth 25000
variable {X I : Finset V} {B : V → Finset V}
def lowTests (s : Bucket) :=
  (List.range 11).any fun j =>
    let o := s.filter (fun y => !(y.testBit j))
    F5.FiniteList 11 o && decide (21 ≤ o.length)
theorem lowReject (hi : I.card=27) (l : ∀ x ∈ X, 7 ≤ load I B x)
    {s : Bucket} (test : lowTests s) (v : Present 11 X (I.image B) s) : False := by
  obtain ⟨f,hf,p⟩ := v
  obtain ⟨j,mj,t⟩ := List.any_eq_true.mp test
  let a : Fin 11 := ⟨j,List.mem_range.mp mj⟩
  let o := s.filter (fun y => !(y.testBit j))
  have ck : F5.FiniteList 11 o ∧ 21 ≤ o.length := by
    change (F5.FiniteList 11 o && decide (21 ≤ o.length)) = true at t
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using t
  let x := f a
  have sub : (o.map (F5.rel f)).toFinset ⊆ (I.filter fun i => x ∉ B i).image B := by
    intro U mU
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mU)
    obtain ⟨m,r⟩ := List.mem_filter.mp my
    obtain ⟨i,mi,e⟩ := mem_image.mp (p y m)
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mi,?_⟩,e⟩
    rw [e]
    intro yes
    obtain ⟨b,mb,eq⟩ := mem_image.mp yes
    obtain rfl : b=a := hf.1 eq
    have yb : y.testBit j = true := (mem_filter.mp mb).2
    simp [yb] at r
  have lim := (card_le_card sub).trans card_image_le
  rw [F5.howMany hf ck.1] at lim
  have tot := card_filter_add_card_filter_not (s:=I) (p:=fun i => x ∈ B i)
  change load I B x + (I.filter fun i => x ∉ B i).card=I.card at tot
  have ll : 7 ≤ load I B x := l _ (hf.2 _)
  omega

theorem allLow : ∀ v ∈ weak11, lowTests v=true := by
  have a : weak11.all lowTests := by decide +kernel
  exact List.all_eq_true.mp a

theorem expand11 (c : Cases) (d : Data 11 X (I.image B)) (p : 5 ≤ blocks (I.image B) 5)
    (l : blocks (I.image B) 5 ≤ 11)
    (u : 32 ≤ blocks (I.image B) 4 + 2*blocks (I.image B) 5)
    (v : 59 ≤ blocks (I.image B) 3 + 2*blocks (I.image B) 4 + 3*blocks (I.image B) 5)
    (old : Listed 11 X (I.image B) F5.seeds11) : Listed 11 X (I.image B) union11 := by
  by_cases p6 : 6 ≤ blocks (I.image B) 5
  case neg => exact go d old (by omega) c.jobFive
  have l6 := go d old p6 c.jobNext5
  by_cases p7 : 7 ≤ blocks (I.image B) 5
  case neg =>
    have q := go d l6 (by omega) c.jobSix
    by_cases need : 21 ≤ blocks (I.image B) 4
    · exact False.elim (stop (go d q need c.jobNoOne))
    exact go d q (by omega) c.jobTriple
  exfalso
  have l7 := go d l6 p7 c.jobNext6
  by_cases p8 : 8 ≤ blocks (I.image B) 5
  case neg => exact stop (go d l7 (by omega) c.jobBan7)
  have l8 := go d l7 p8 c.jobNext7
  by_cases p9 : 9 ≤ blocks (I.image B) 5
  case neg => exact stop (go d l8 (by omega) c.jobBan8)
  have l9 := go d l8 p9 c.jobNext8
  by_cases p10 : 10 ≤ blocks (I.image B) 5
  case neg => exact stop (go d l9 (by omega) c.jobBan9)
  have l10 := go d l9 p10 c.jobNext9
  by_cases p11 : 11 ≤ blocks (I.image B) 5
  case neg => exact stop (go d l10 (by omega) c.jobBan10)
  have l11 := go d l10 p11 c.jobNext10
  exact stop (go d l11 (by omega) c.jobBan11)

theorem noSix11 (h : Pack X I B) (k : X.card=11) (c : I.card=27)
    (w : weight I B=113) (r) (mr : r ∈ I) : (B r).card ≤ 5 := by
  have big (i) (mi : i ∈ I) : (B i).card ≤ 6 := by
    by_contra! gt
    have t := wide h (by omega) (by omega) mi (by omega) (by omega)
    have v := (card_le_card (h.sub _ mi)).trans k.le
    rw [w,k,c] at t
    generalize (B i).card=o at gt v t
    interval_cases o <;> norm_num [Nat.choose] at t
  by_contra! bad
  have sr : (B r).card=6 := by have := big _ mr;omega
  let J := I.erase r
  have jc : J.card=26 := by unfold J;rw [card_erase_of_mem mr,c]
  have sub : J ⊆ I := erase_subset _ _
  have t : weight J B=107 := by
    unfold weight at w ⊢
    rw [← add_sum_erase _ _ mr,sr] at w
    unfold J;omega
  have a (i) (mi : i ∈ J) : (B i ∩ B r).card ≤ 2 :=
    h.meet _ (sub mi) _ mr (mem_erase.mp mi).1
  by_cases bx : ∃ j ∈ J, 5 ≤ (B j \ B r).card
  · obtain ⟨j,mj,b5⟩ := bx
    have cover : B j \ B r = X \ B r :=
      eq_of_subset_of_card_le (sdiff_subset_sdiff (h.sub _ (sub mj)) (Subset.refl _))
        (by rw [card_sdiff_of_subset (h.sub _ mr),k,sr];exact b5)
    have t1 : (B j \ B r).card=5 := by rw [cover,card_sdiff_of_subset (h.sub _ mr),k,sr]
    let L := J.erase j
    have lc : L.card=25 := by unfold L;rw [card_erase_of_mem mj,jc]
    have out (i) (mi : i ∈ L) : B i \ B r ⊆ B i ∩ B j := by
      intro x mx
      have s : x ∈ B j \ B r := by
        rw [cover];exact mem_sdiff.mpr ⟨h.sub _ (sub (mem_erase.mp mi).2) (mem_sdiff.mp mx).1,(mem_sdiff.mp mx).2⟩
      exact mem_inter.mpr ⟨(mem_sdiff.mp mx).1,(mem_sdiff.mp s).1⟩
    have meet (i) (mi : i ∈ L) : (B i ∩ B j).card ≤ 2 :=
      h.meet _ (sub (mem_erase.mp mi).2) _ (sub mj) (mem_erase.mp mi).1
    have s (i) (mi : i ∈ L) : (B i).card ≤ 4 := by
      have b := (card_le_card (out i mi)).trans (meet i mi)
      have := a i (mem_erase.mp mi).2
      have := card_sdiff_add_card_inter (B i) (B r)
      omega
    have total := sum_le_card_nsmul L (fun i => (B i).card) 4 s
    rw [lc,smul_eq_mul] at total
    have tj : (B j).card + ∑ i ∈ L, (B i).card = 107 := (add_sum_erase _ _ mj).trans t
    have gj := big j (sub mj)
    omega
  push Not at bx
  have q := tripleBudget (restrictPack h sub) (B r) 1 2 rfl
  simp only [Nat.choose_one_right,sr,card_sdiff_of_subset (h.sub r mr),k] at q
  let T := X \ B r
  have tc : T.card=5 := by unfold T;rw [card_sdiff_of_subset (h.sub r mr),k,sr]
  have one : (J.filter (fun i => (B i \ B r).card=4)).card≤1 := by
    apply card_le_one.mpr
    intro i mi j mj
    obtain ⟨vi,ci⟩ := mem_filter.mp mi
    obtain ⟨vj,cj⟩ := mem_filter.mp mj
    by_contra ne
    have u := card_le_card (show (B i \ B r) ∪ (B j \ B r) ⊆ T from union_subset
      (sdiff_subset_sdiff (h.sub _ (sub vi)) (Subset.refl _))
      (sdiff_subset_sdiff (h.sub _ (sub vj)) (Subset.refl _)))
    have l := (card_le_card (show (B i \ B r) ∩ (B j \ B r) ⊆ B i ∩ B j from
      inter_subset_inter sdiff_subset sdiff_subset)).trans (h.meet i (sub vi) j (sub vj) ne)
    have v := card_union_add_card_inter (B i \ B r) (B j \ B r)
    omega
  have y := sum_le_sum (s:=J)
    (f:=fun i => 4*(B i).card)
    (g:=fun i => 14+(B i ∩ B r).card*(B i \ B r).card.choose 2+
      2*(if (B i \ B r).card=4 then 1 else 0)) (by
      intro i mi
      have v := a _ mi
      have u := bx _ mi
      rw [← card_sdiff_add_card_inter (B i) (B r)]
      generalize (B i ∩ B r).card=m at v ⊢
      generalize (B i \ B r).card=n at u ⊢
      interval_cases m <;> interval_cases n <;> decide)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,jc,← card_filter] at y
  norm_num [Nat.choose] at q
  unfold weight at t
  omega

theorem basis11 (c : Cases) : Chart 11 113 G28.eleven := by
  intro X I B h hx hi w lx
  have sm := noSix11 h hx hi w
  have p : freq I B 5 ≤ 11 :=
    (fiveBound (restrictPack h (filter_subset _ _)) (by omega) (fun i m => (mem_filter.mp m).2)).trans hx.le
  have u := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 4+(if (B j).card=5 then 1 else 0)) (by
     intro j mj;have := sm j mj;split <;> omega)
  have v := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 3+(if (B j).card=4 then 1 else 0)+2*(if (B j).card=5 then 1 else 0))
    (by intro j mj;have := sm j mj;split_ifs <;> omega)
  have x := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 2+(if (B j).card=3 then 1 else 0)+2*(if (B j).card=4 then 1 else 0)+
      3*(if (B j).card=5 then 1 else 0)) (by intro j mj;have := sm j mj;split_ifs <;> omega)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hi,← card_filter] at u v x
  change weight I B ≤ 27*4+freq I B 5 at u
  change weight I B ≤ 27*3+freq I B 4+2*freq I B 5 at v
  change weight I B ≤ 27*2+freq I B 3+2*freq I B 4+3*freq I B 5 at x
  have d := prep h hx
  have f3 := frequency h (k:=3) (by decide)
  have f4 := frequency h (k:=4) (by decide)
  have f5 := frequency h (k:=5) (by decide)
  obtain ⟨sy,inc,ep,_⟩ := F5.extracted h hx
  have pb : 5 ≤ (F5.binsOf I B 5).card := by
    rw [ep]
    exact (show 5 ≤ freq I B 5 by omega)
  have a := F5.classify11 ⟨sy.p,pb,by simp⟩
  have old := F5.listedMono a (Subset.trans subset_union_left inc)
  obtain ⟨t,mt,rep⟩ := expand11 c d (by omega) (by omega) (by omega) (by omega) old
  rw [union11,List.mem_append] at mt
  rcases mt with m|m
  · exact ⟨_,m,rep⟩
  exact False.elim (lowReject hi (lx rfl) (allLow _ m) rep)
#print axioms basis11
end G28
