import Small10
open Finset
namespace Sharp
open Z (Pack weight)
variable {X I : Finset V} {B : V → Finset V}
set_option maxHeartbeats 1700000
theorem thin114 (h : Pack X I B) (hx : X.card=10) (hi : I.card=29) (w : 114 ≤ weight I B)
    {x y} (mx : x ∈ X) (my : y ∈ X) (ne : x≠y)
    (many : 5 ≤ (I.filter (fun i => x ∈ B i ∧ y ∈ B i)).card) :
    weight I B=114 ∧ ∀ i ∈ I, (B i).card<4 → x ∈ B i := by
  have small := tenSharp30 h hx hi w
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


end Sharp
namespace Best
open Z (Pack weight load)
set_option maxHeartbeats 2500000
variable {X I : Finset F5.V} {B : F5.V → Finset F5.V}

theorem noPair (cert : Cover10) (h : Pack X I B) (hx : X.card=10) (hi : I.card=29) (w : weight I B=114)
    (cap : ∀ x ∈ X, load I B x ≤12)
    (lt : ∀ x ∈ X, load I B x=12 → ∃ i ∈ I, x ∈ B i ∧ (B i).card<4)
    {x y} (mx : x ∈ X) (my : y ∈ X) (ne : x≠y) :
    (I.filter (fun i => x ∈ B i ∧ y ∈ B i)).card ≤ 4 := by
  have small := Sharp.tenSharp30 h hx hi w.ge
  let L := I.filter fun i => (B i).card=4
  have ls : L ⊆ I := filter_subset _ _
  have full (i) (mi : i∈L) : (B i).card=4 := (mem_filter.mp mi).2
  have low (u) (mu : u∈X) : load L B u ≤11 := by
    have a := cap u mu
    have b : L.filter (u ∈ B ·) ⊆ I.filter (u ∈ B ·) := filter_subset_filter _ ls
    have c : load L B u ≤ load I B u := card_le_card b
    by_contra! gt
    obtain ⟨i,mi,ui,short⟩ := lt u mu (by omega)
    have r : L.filter (u ∈ B ·) ⊂ I.filter (u ∈ B ·) :=
      ⟨b,fun back => short.ne (full _ (mem_filter.mp (back (mem_filter.mpr ⟨mi,ui⟩))).1)⟩
    have := card_lt_card r
    unfold load at a gt
    omega
  have y0 := sum_le_sum low
  rw [Z.loadTotal (Z.restrictPack h ls).sub,sum_const,smul_eq_mul,hx] at y0
  have v : weight L B=L.card*4 := sum_eq_card_nsmul full
  have q := sum_le_sum (s:=I) (f:=fun i => (B i).card)
    (g:=fun i => 3+if (B i).card=4 then 1 else 0)
    (by intro i mi;have := small i mi;split <;> omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,hi,← card_filter] at q
  change weight I B ≤ 29*3+L.card at q
  have lc : L.card=27 := by omega
  by_contra! gt
  have next := (Sharp.thin114 h hx hi w.ge mx my ne gt).2
  have back := (Sharp.thin114 h hx hi w.ge my mx ne.symm (by simp only [and_comm] at gt ⊢; exact gt)).2
  have eq (p : F5.V → Prop) [DecidablePred p] (ok : ∀ i ∈ I, (B i).card<4 → p i) :
      (I.filter p).card=2+(L.filter p).card := by
    have f : (I.filter p) \ (L.filter p) = I \ L := by
      ext j
      simp only [mem_sdiff,mem_filter]
      constructor
      · rintro ⟨⟨m,s⟩,t⟩;exact ⟨m,fun e => t ⟨e,s⟩⟩
      rintro ⟨m,t⟩
      have v := small j m
      have n : (B j).card≠4 := fun e => t (mem_filter.mpr ⟨m,e⟩)
      exact ⟨⟨m,ok _ m (by omega)⟩,fun e => t e.1⟩
    have a := card_sdiff_of_subset (filter_subset_filter p ls)
    rw [f,card_sdiff_of_subset ls,hi,lc] at a
    omega
  have lx : load L B x ≤ 10 := by
    have a := cap x mx
    unfold load at *
    rw [eq _ next] at a
    omega
  have ly : load L B y ≤ 10 := by
    have a := cap y my
    unfold load at *
    rw [eq _ back] at a
    omega
  have s := pair27 cert (Z.restrictPack h ls) hx lc full low mx my ne lx ly
  rw [eq _ (fun j mj small => ⟨next j mj small,back j mj small⟩)] at gt
  omega
#print axioms noPair
end Best
