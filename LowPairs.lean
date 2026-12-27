import Retag
open Finset Z R2
namespace Best
open Mark (M P)
set_option maxHeartbeats 800000
variable {A : M}
theorem atTen (cert : Cover10) (a : Better) (f : Free A) (m : total A=348)
    (i : P) (di : d A i=10) (x : P) (mx : x ∈ row A i) (y : P) (my : y ∈ row A i) (ne : x≠y) :
    (row (tr A) x ∩ row (tr A) y).card≤5 := by
  let I := univ.erase i
  obtain ⟨g,inj⟩ := G30.chooseTag (show (row A i).card≤29 from di.le.trans (by decide))
  let X := (row A i).image g
  let C := G30.proj A (row A i) g
  have card : X.card=10 := (card_image_of_injOn inj).trans di
  have c : (univ : Finset F5.V).card=29 := by simp [F5.V]
  have hp : Pack X I C := G30.projPack (i:=i) f (Subset.refl _) inj
  obtain ⟨B,h,wt,mapEq,lc,pr⟩ := reindex hp (by simp [I])
  have w : weight univ B=114 := by
    have z := regularCost a f m i
    rw [di] at z
    have v : cost A i=114 := by omega
    exact wt.trans ((G30.projWeight A i inj).trans ((occCost A i).trans v))
  have sm := Sharp.tenSharp30 h card c w.ge
  have mt := (trTotal A).trans m
  have ft := trFree f
  have loadEq (j) (mj : j ∈ row A i) : load univ B (g j)+1=d (tr A) j := by
    rw [lc]
    exact G30.colLoad (A:=A) (i:=i) (Subset.refl _) inj mj
  have hits (j) (mj : j ∈ row A i) (b : P) : g j ∈ C b ↔ b ∈ row (tr A) j := by
    change g j ∈ (row A i ∩ row A b).image g ↔ _
    constructor
    · intro h0
      obtain ⟨u,mu,gu⟩ := mem_image.mp h0
      obtain rfl := inj (mem_inter.mp mu).1 mj gu
      simpa [row,tr] using (mem_inter.mp mu).2
    intro q
    exact mem_image_of_mem _ (mem_inter.mpr ⟨mj,by simpa [row,tr] using q⟩)
  have upper (v) (mv : v ∈ X) : load univ B v≤12 := by
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mv
    have l := loadEq j mj
    have r := range a ft mt j
    omega
  have weak (v) (mv : v ∈ X) (l : load univ B v=12) :
      ∃ j ∈ univ, v ∈ B j ∧ (B j).card<4 := by
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mv
    have r : d (tr A) j=13 := by have := loadEq j mj;omega
    by_contra! no
    have t := G30.around f di mj (by
      intro u mu
      have im : u ∈ I := mem_erase.mpr ⟨(mem_erase.mp mu).1,mem_univ _⟩
      have v : C u ∈ univ.image B := mapEq.symm ▸ mem_image_of_mem C im
      obtain ⟨b,_,ex⟩ := mem_image.mp v
      have hit := (hits j mj u).mpr (mem_erase.mp mu).2
      rw [← ex] at hit
      have v := no b (mem_univ _) hit
      have eq' := Nat.le_antisymm (sm b (mem_univ _)) v
      rw [ex] at eq'
      unfold C G30.proj at eq'
      rw [card_image_of_injOn (inj.mono inter_subset_left)] at eq'
      exact eq')
    have high := regularCost a ft mt j
    rw [r] at high
    have := t.2 r
    omega
  have q := noPair cert h card c w upper weak
    (mem_image_of_mem g mx) (mem_image_of_mem g my) (fun e => ne (inj mx my e))
  let S := row (tr A) x ∩ row (tr A) y
  have eq : I.filter (fun j => g x ∈ C j ∧ g y ∈ C j) = S.erase i := by
    ext j
    simp only [I,S,mem_filter,mem_inter,mem_erase,mem_univ,true_and,and_true,hits x mx,hits y my]
  have mi : i ∈ S := mem_inter.mpr ⟨by simpa [row,tr] using mx,by simpa [row,tr] using my⟩
  rw [pr,eq,card_erase_of_mem mi] at q
  change S.card≤5
  omega
#print axioms atTen
end Best