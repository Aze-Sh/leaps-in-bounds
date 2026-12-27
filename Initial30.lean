import Low30
import HighBound30
import Top12
import Tag30
import Applied30
open Finset Z R2
namespace G30
set_option maxHeartbeats 2000000
variable {A : M} {i : V} {S : Finset Pt}

theorem no128 (f : Free A) (mass : 349 ≤ total A) (l : d A i ≤ 14)
    (sub : S ⊆ row A i) (size : S.card=12) : occ A i S < 128 := by
  obtain ⟨g,inj⟩ := chooseTag (show S.card≤29 by omega)
  let J := univ.erase i
  let R := proj A S g
  have h : Pack (S.image g) J R := projPack f sub inj
  have c : J.card=29 := by simp [J]
  have z : (S.image g).card=12 := (card_image_of_injOn inj).trans size
  have u : weight J R = occ A i S := projWeight _ _ inj
  obtain ⟨bd,lb,ub⟩ := tw h z (by omega) (by omega)
  by_contra! bad
  have w : weight J R = J.card*4+12 := by omega
  have b := lb w (by omega)
  have sm := ub w (by omega)
  obtain ⟨sy,inc,ep,eq⟩ := extracted h z
  have a := sum_congr (s₁:=J) rfl (f:=fun j => (R j).card)
    (g:=fun j => 4+if (R j).card=5 then 1 else 0) (by
      intro j mj;have := sm _ mj;have := b _ mj;split <;> omega)
  have e := sum_congr (s₁:=J) rfl (f:=fun j => (R j).card+(if (R j).card=4 then 1 else 0))
    (g:=fun _ => 5) (by
      intro j mj;have := sm _ mj;have := b _ mj;split <;> omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at a e
  have t : (∑ j ∈ J, (R j).card) = 128 := by change weight J R=128;omega
  rw [t,c] at a e
  change 128 = 29*4+(J.filter fun i => (R i).card=5).card at a
  change 128 + (J.filter fun i => (R i).card=4).card=29*5 at e
  have p12 : (J.filter fun j => (R j).card=5).card=12 := by omega
  have q17 : (J.filter fun j => (R j).card=4).card=17 := by omega
  have p := top12 sy (ep.trans p12) (eq.trans q17)
  have d0 := ext128 f sub inj size (F5.presentMono p inc)
  have sp := splitMass A i S
  omega

theorem no137 (f : Free A) (mass : 349 ≤ total A) (l : d A i ≤ 14)
    (sub : S ⊆ row A i) (size : S.card=13) : occ A i S < 137 := by
  have b := thirt (rowBound _ f i S sub) size (by simp) (by simp)
  rw [← occWeight,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at b
  by_contra! big
  have z : occ A i S=137 := by omega
  apply denseDone (n:=30) (v:=137) (Or.inr rfl) rfl A i S f sub size z
  intro x mx
  have v := no128 f mass l ((erase_subset x S).trans sub) (by rw [card_erase_of_mem mx,size])
  unfold occ at v z
  rw [← add_sum_erase _ _ mx] at z
  omega

theorem no121 (f : Free A) (k : d A i=11) (w : cost A i=121) :
    ∃ x ∈ row A i, d (tr A) x=6 := by
  by_contra! no
  have p := packRow A f i
  let I := univ.erase i
  let B j := row A i ∩ row A j
  have c : I.card=29 := by simp [I]
  have u : weight I B=121 := w
  have sm (j) (mj : j ∈ I) : (B j).card ≤ 5 := by
    by_contra! bad
    have h := wide p (show (row A i).card≤13 by change d A i≤13;omega)
      (show 25≤I.card by omega) mj bad (by change d A i - (B j).card ≤ 7;omega)
    have g : (B j).card≤11 := (card_le_card (p.sub j mj)).trans k.le
    change 14*weight I B ≤ 14*(B j).card+(I.card-1)*50+
      3*((B j).card*(d A i-(B j).card).choose 2)+2*(d A i-(B j).card).choose 3 at h
    rw [k,c,u] at h
    generalize (B j).card=x at g bad h
    interval_cases x <;> norm_num [Nat.choose] at h
  have hi (x) (mx : x ∈ row A i) : 6 ≤ load I B x := by
    have r := ten (packDelete p x) (by rw [card_erase_of_mem mx,show (row A i).card=11 from k])
      (by simp) (fun j mj => (card_le_card (erase_subset _ _)).trans (sm j mj))
    have b := weightErase x I B
    have t : (I.filter (fun j => x ∈ B j)) = (row (tr A) x).erase i := by
      ext a
      simp only [I,B,mem_filter,mem_erase,mem_univ,true_and,mem_inter,mx]
      simp [row,tr]
    have e : load I B x+1=d (tr A) x := by
      rw [load,t]
      exact card_erase_add_one (show i ∈ row (tr A) x by simpa [row,tr] using mx)
    change weight I (fun j => (B j).erase x) ≤ 4*I.card at r
    have := no x mx
    omega
  exact (no11Weak node0_0 strong0_0 p k c hi sm).ne u
#print axioms no128
#print axioms no121
end G30
