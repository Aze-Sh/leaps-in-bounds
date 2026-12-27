import Repair310
open Finset Z R2
namespace D310
set_option maxHeartbeats 880000
set_option maxRecDepth 16000
variable {X I L : Finset U} {B : U→Finset U}


theorem nearNine (h : Pack X I B) (hx : 12≤X.card) (ls : L⊆I) (lc : L.card=9)
    (lin : ∀ j∈L,∀ k∈L,j≠k→(B j ∩ B k).card≤1)
    (sm : ∀ x∈X, load L B x≤3) (cl : 3*X.card≤weight L B+1) :
    X.card=12 ∧ weight I B≤I.card*4+6 := by
  let miss x := 3-load L B x
  have point (x) (mx : x∈X) : load L B x+miss x=3 := Nat.add_sub_of_le (sm x mx)
  have u := sum_congr (s₁:=X) rfl point
  rw [sum_add_distrib,loadTotal (fun j mj=>h.sub j (ls mj)),sum_const,smul_eq_mul] at u
  have small (j) (mj : j∈L) : (B j).card≤4 := by
    have z := sum_congr (s₁:=B j) rfl (fun x mx=>point x (h.sub j (ls mj) mx))
    rw [sum_add_distrib,sumLoads,←add_sum_erase _ _ mj,inter_self,sum_const,smul_eq_mul] at z
    have b := sum_le_card_nsmul (L.erase j) (fun k=>(B j ∩ B k).card) 1 (by
      intro k mk
      exact lin _ mj _ (mem_erase.mp mk).2 (mem_erase.mp mk).1.symm)
    rw [smul_eq_mul,card_erase_of_mem mj,lc] at b
    have a : ∑ x∈B j,miss x ≤ ∑ x∈X,miss x := sum_le_sum_of_subset (h.sub _ (ls mj))
    omega
  have cap := sum_le_card_nsmul L (fun j=>(B j).card) 4 small
  rw [smul_eq_mul,lc] at cap
  change weight L B≤9*4 at cap
  have xc : X.card=12 := by omega
  refine ⟨xc,?_⟩
  by_cases good : ∀ j∈L,(B j).card=4
  · have v := nineBudget h xc ls lc good lin
    omega
  push Not at good
  obtain ⟨m,mm,s⟩ := good
  have left := sum_le_card_nsmul (L.erase m) (fun j=>(B j).card) 4
    (fun j mj=>small _ (mem_erase.mp mj).2)
  have mx := small m mm
  rw [smul_eq_mul,card_erase_of_mem mm,lc] at left
  have e : (B m).card + ∑ j∈L.erase m,(B j).card = weight L B := add_sum_erase L (fun j =>(B j).card) mm
  have sz : (B m).card=3 := by omega
  have all : ∑ x∈X,miss x=1 := by omega
  have four (j) (mj : j∈L.erase m) : (B j).card=4 := by
    have p := sum_le_card_nsmul ((L.erase m).erase j) (fun k=>(B k).card) 4
      (fun k mk=>small _ (mem_erase.mp (mem_erase.mp mk).2).2)
    rw [smul_eq_mul,card_erase_of_mem mj,card_erase_of_mem mm,lc] at p
    rw [←add_sum_erase _ _ mj] at e
    have := small _ (mem_erase.mp mj).2
    omega
  obtain ⟨y,xy,low⟩ : ∃ y∈X,0<miss y := by
    by_contra! no
    have z := sum_eq_zero (s:=X) (f:=miss) (fun x mx=>Nat.eq_zero_of_le_zero (no x mx))
    omega
  have over := single_le_sum (f:=miss) (fun _ _=>Nat.zero_le _) xy
  have ym := point y xy
  have y2 : load L B y=2 := by omega
  have ind (x) (mx : x∈X) : miss x=(if x=y then 1 else 0) := by
    by_cases v : x=y
    · rw [if_pos v,v];omega
    have z := single_le_sum (f:=miss) (fun _ _=>Nat.zero_le _) (mem_erase.mpr ⟨v,mx⟩)
    rw [←add_sum_erase _ _ xy] at all
    rw [if_neg v];omega
  have eq (j) (mj : j∈L) :
      (∑ k∈L,(B j ∩ B k).card)+(if y∈B j then 1 else 0)=(B j).card*3 := by
    have z := sum_congr (s₁:=B j) rfl (fun x vx=>point x (h.sub j (ls mj) vx))
    rw [sum_add_distrib,sumLoads,sum_congr (s₁:=B j) rfl
      (fun x vx=>ind x (h.sub j (ls mj) vx)),sum_ite_eq',sum_const,smul_eq_mul] at z
    exact z
  have each (j) (mj : j∈L.erase m) :
      1 ≤ (B m ∩ B j).card+(if y∈B j then 1 else 0) := by
    have jm := (mem_erase.mp mj).2
    have p := sum_le_card_nsmul ((L.erase m).erase j) (fun k=>(B j ∩ B k).card) 1
      (fun k mk=>lin _ jm _ (mem_erase.mp (mem_erase.mp mk).2).2 (mem_erase.mp mk).1.symm)
    rw [smul_eq_mul,card_erase_of_mem mj,card_erase_of_mem mm,lc] at p
    have q := eq j jm
    rw [←add_sum_erase _ _ mm,←add_sum_erase _ _ mj,inter_self,four j mj,inter_comm (B j) (B m)] at q
    omega
  have q := eq m mm
  rw [←add_sum_erase _ _ mm,inter_self,sz] at q
  have r : (if y∈B m then 1 else 0)+(∑ j∈L.erase m,if y∈B j then 1 else 0)=2 := by
    rw [←show (∑ j∈L,if y∈B j then 1 else 0)=2 by rw [←card_filter];exact y2]
    exact add_sum_erase L (fun j=>if y∈B j then (1:ℕ) else 0) mm
  have endSum : (∑ _∈L.erase m,(1:ℕ))=8 := by
    rw [sum_const,smul_eq_mul,card_erase_of_mem mm,lc]
  have t := sum_le_sum each
  rw [sum_add_distrib,endSum] at t
  have no : y∉B m := by intro z;rw [if_pos z] at q r;omega
  have tight := (sum_eq_sum_iff_of_le each).mp (by rw [endSum,sum_add_distrib];omega)
  refine repaired h xc ls lc lin mm xy no sz four ?_
  intro j mj
  have b := tight _ mj
  rw [inter_comm (B m) (B j)] at b
  by_cases w : y∈B j
  · have sub : B j ∩ insert y (B m) ⊆ insert y (B j ∩ B m) := by
      intro u mu
      obtain ⟨r,s⟩ := mem_inter.mp mu
      rcases mem_insert.mp s with z|z
      · exact mem_insert.mpr (Or.inl z)
      exact mem_insert.mpr (Or.inr (mem_inter.mpr ⟨r,z⟩))
    rw [if_pos w] at b
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
  rw [inter_insert_of_notMem w];rw [if_neg w] at b;omega
#print axioms nearNine
end D310
