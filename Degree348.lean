import Bound348
open Finset Z R2
namespace Best
open Mark (M P send recv costLarge noPay lowPaid giveThirteen conserved)
set_option maxHeartbeats 3800000
variable {A : M}
structure Better : Prop where
  r11 : Mark.Rows11
  r12 : Mark.Rows12
  a11 : ∀ v ∈ Mark.k11, Wider.Avoid 11 7 v
  a12 : ∀ v ∈ Mark.k12, Wider.Avoid 12 10 v

open G30 (chooseTag proj projPack projWeight extracted top12 ext128)
variable {S : Finset G30.Pt} {i : P}
theorem no128 (f : Free A) (mass : 348 ≤ total A) (l : d A i ≤ 12)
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


open Mark (fixIndex lists11 lists12)
theorem done11 (cases : Better) (f : Free A) (m : total A=348) (i : P)
    (k : d A i=11) (w : cost A i=120) (l : ∀ x ∈ row A i,8 ≤ d (tr A) x) : False := by
  obtain ⟨g,inj⟩ := G30.chooseTag (show (row A i).card ≤ 29 from k.le.trans (by decide))
  let S := row A i
  let X := S.image g
  let B := G30.proj A S g
  let I := univ.erase i
  have h : Pack X I B := G30.projPack f (Subset.refl _) inj
  obtain ⟨D,pk,v,y,n⟩ := fixIndex h (by simp [I])
  have wt : weight univ D=120 :=
    v.trans ((G30.projWeight A i inj).trans ((occCost A i).trans w))
  have lo (x) (mx : x ∈ X) : 7 ≤ load univ D x := by
    rw [n]
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mx
    have e : load I B (g j)+1 = d (tr A) j :=
      G30.colLoad (A:=A) (i:=i) (Subset.refl _) inj mj
    have := l j mj
    omega
  obtain ⟨s,ms,r⟩ := lists11 cases.r11 pk ((card_image_of_injOn inj).trans k) (by simp) wt lo
  rw [y] at r
  have z := cases.a11 s ms A f i k g inj r
  have t := splitMass A i (row A i)
  rw [occCost,w,k,m,show (row A i).card=11 from k] at t
  omega

theorem done12 (cases : Better) (f : Free A) (m : total A=348) (i : P)
    (k : d A i=12) (w : cost A i=127) : False := by
  obtain ⟨g,inj⟩ := G30.chooseTag (show (row A i).card ≤ 29 from k.le.trans (by decide))
  have h := G30.projPack (i:=i) f (Subset.refl _) inj
  obtain ⟨D,pk,v,y,_⟩ := fixIndex h (by simp)
  have wt : weight univ D=127 :=
    v.trans ((G30.projWeight A i inj).trans ((occCost A i).trans w))
  obtain ⟨s,ms,r⟩ := lists12 cases.r12 pk ((card_image_of_injOn inj).trans k) (by simp) wt
  rw [y] at r
  have z := cases.a12 s ms A f i k g inj r
  have t := splitMass A i (row A i)
  rw [occCost,w,k,m,show (row A i).card=12 from k] at t
  omega

theorem rule (a : Better) (f : Free A) (m : total A=348) (i : P) :
    2*cost A i+30*d A i+send A i ≤ 2*(d A i*(d A i-1))+348+recv A i := by
  have pk := packRow A f i
  have c : (univ.erase i).card=29 := by simp
  by_cases lo : d A i ≤ 9
  · have v := smallK pk lo
    rw [c] at v
    change 3*cost A i ≤ (d A i).choose 3+29*8 at v
    have u : send A i ≤ d A i * 4 := by
      apply sum_le_card_nsmul (n:=4)
      intro j _
      unfold Mark.unit
      split_ifs <;> decide
    have g : 8 ≤ d A i → send A i=0 := fun l => noPay A i l (by omega)
    generalize d A i=k at lo v u g ⊢
    interval_cases k <;> norm_num [Nat.choose] at v u g ⊢ <;> omega
  by_cases q : d A i=13
  · have z := giveThirteen f q
    rw [q];omega
  rw [noPay A i (by omega) q,add_zero]
  have u := nonneg A (by decide) (by decide) f i
  unfold bill money R2.b at u
  by_cases ten : d A i=10
  · rw [ten]
    by_cases ge : 115 ≤ cost A i
    · have := lowPaid f ten ge;omega
    omega
  by_cases el : d A i=11
  · rw [el] at u ⊢
    by_cases v : ∃ x ∈ row A i, d (tr A) x ≤ 7
    · obtain ⟨x,mx,sm⟩ := v
      have z := single_le_sum (f:=fun x => Mark.unit (tr A) x i) (fun _ _ => Nat.zero_le _) mx
      change Mark.unit (tr A) x i ≤ recv A i at z
      rw [show Mark.unit (tr A) x i=4 from if_pos sm] at z
      omega
    push Not at v
    have n : cost A i ≠121 := by
      intro bad
      obtain ⟨x,mx,g⟩ := G30.no121 f el bad
      have := v _ mx
      omega
    have n2 : cost A i ≠120 := fun bad => done11 a f m i el bad v
    omega
  by_cases tw : d A i=12
  · have z := no128 f m.ge (show d A i≤12 by omega) (Subset.refl _) tw
    rw [occCost] at z
    have v : cost A i≠127 := done12 a f m i tw
    rw [tw];omega
  have d0 : 14 ≤ d A i := by omega
  have v := costLarge A f i (by omega)
  have lim : d A i≤30 := (card_le_univ _).trans (by simp)
  generalize d A i=k at d0 v lim ⊢
  interval_cases k <;> norm_num at v ⊢ <;> omega


#print axioms rule
end Best
