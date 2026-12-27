import Labels339
open Finset Z R2
namespace Span
set_option maxHeartbeats 3400000
variable {A : Mat30}
theorem restricted (blank : Blank (tr A)) (i : V) :
    total A+10 ≤ d A i+cost A i+10*(30-d A i)+extra A i (row A i) := by
  let S := row A i
  have e (j : V) : (row (tr A) j).card =
      (if A i j = true then 1 else 0) + (out A i j).card := by
    by_cases v : A i j = true
    · have m : i ∈ row (tr A) j := by simp [row,tr,v]
      rw [if_pos v,out,Nat.add_comm,card_erase_add_one m]
    have m : i ∉ row (tr A) j := by simp [row,tr,v]
    rw [if_neg v,out,erase_eq_of_notMem m,zero_add]
  have E : total A = d A i + ∑ j, (out A i j).card := by
    rw [← trTotal]
    unfold total weight
    rw [sum_congr rfl (fun j _ => e j),sum_add_distrib,← card_filter]
    rfl
  have t := sum_le_sum (s:=Sᶜ)
    (f:=fun j => (out A i j).card+(if j=dummy then 10 else 0))
    (g:=fun j => 10+((out A i j).card-10)) (by
      intro j _
      by_cases no : j=dummy
      · subst j
        simp [out,show row (tr A) dummy=∅ from blank]
      rw [if_neg no];omega)
  have m : dummy ∈ Sᶜ := mem_compl.mpr (noDummy blank i)
  rw [sum_add_distrib,sum_ite_eq',if_pos m,sum_add_distrib,sum_const,smul_eq_mul,card_compl,Fintype.card_fin] at t
  rw [E,← sum_add_sum_compl S,← occCost]
  change _ ≤ d A i+occ A i S+10*(30-S.card)+extra A i S
  unfold occ extra
  omega
open G30 (chooseTag proj projPack projWeight extracted top12 ext128)
theorem tight128 (f : Free A) (mass : total A=339) (blank : Blank (tr A))
    (i : V) (k : d A i=12) : cost A i < 128 := by
  let S := row A i
  have size : S.card=12 := k
  have sub : S ⊆ row A i := Subset.refl _
  rw [← occCost]
  change occ A i S < 128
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
  have sp := restricted blank i
  rw [← occCost] at sp
  change total A+10 ≤ d A i+occ A i S+10*(30-d A i)+extra A i S at sp
  omega


structure RightCases : Prop where
  first : Mark.Rows11
  second : Mark.Rows12
  out11 : Mark.All11
  out12 : Mark.All12

open Mark (lists11 lists12 fixIndex)
theorem noRight11 (cases : RightCases) (f : Free A) (m : total A=339)
    (blank : Blank (tr A)) (i : V) (k : d A i=11) (w : cost A i=120)
    (l : ∀ x ∈ row A i,8 ≤ d (tr A) x) : False := by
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
  obtain ⟨s,ms,r⟩ := lists11 cases.first pk ((card_image_of_injOn inj).trans k) (by simp) wt lo
  rw [y] at r
  have z := cases.out11 s ms A f i k g inj r
  have t := restricted blank i
  rw [w,k,m] at t
  omega

theorem noRight12 (cases : RightCases) (f : Free A) (m : total A=339)
    (blank : Blank (tr A)) (i : V) (k : d A i=12) (w : cost A i=127) : False := by
  obtain ⟨g,inj⟩ := G30.chooseTag (show (row A i).card ≤ 29 from k.le.trans (by decide))
  have h := G30.projPack (i:=i) f (Subset.refl _) inj
  obtain ⟨D,pk,v,y,_⟩ := fixIndex h (by simp)
  have wt : weight univ D=127 :=
    v.trans ((G30.projWeight A i inj).trans ((occCost A i).trans w))
  obtain ⟨s,ms,r⟩ := lists12 cases.second pk ((card_image_of_injOn inj).trans k) (by simp) wt
  rw [y] at r
  have z := cases.out12 s ms A f i k g inj r
  have t := restricted blank i
  rw [w,k,m] at t
  omega

#print axioms noRight11
#print axioms noRight12
#print axioms tight128
end Span
