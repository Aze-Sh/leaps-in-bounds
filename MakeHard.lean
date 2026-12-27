import Hard30
open Finset Z R2
namespace Best
open Mark (M P)
set_option maxHeartbeats 3300000
variable {A : M}

theorem existsLarge (c : Cover10) (a : Better) (f : Free A) (m : total A=348) :
    ∃ i, d A i=12 := by
  by_contra! no
  have v := sum_congr (s₁:=univ) rfl (f:=d A) (g:=fun _ => 11)
    (fun i _ => (band c a f m i).resolve_right (no i))
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at v
  change total A=30*11 at v
  omega

theorem makeHard (c : Cover10) (a : Better) (f : Free A) (m : total A=348) :
    ∃ (X : Finset F5.V) (B : F5.V → Finset F5.V), Pack X univ B ∧ X.card=12 ∧
      weight univ B=126 ∧ (∀ j,(B j).card≤5) ∧ Hard X (univ.image B) := by
  obtain ⟨i,di⟩ := existsLarge c a f m
  obtain ⟨g,inj⟩ := G30.chooseTag (show (row A i).card≤29 from di.le.trans (by decide))
  let I := univ.erase i
  let X := (row A i).image g
  let C := G30.proj A (row A i) g
  let L := lowSet A
  have l : L ⊆ I := by
    intro j mj
    have k : d A j=11 := (mem_filter.mp mj).2
    exact mem_erase.mpr ⟨by rintro rfl;omega,mem_univ _⟩
  have n : I.card=29 := by simp [I]
  have x : X.card=12 := (card_image_of_injOn inj).trans di
  have h : Pack X I C := G30.projPack f (Subset.refl _) inj
  have eq : cost A i=126 := by have u := regularCost a f m i;rw [di] at u;omega
  have w : weight I C=126 := (G30.projWeight A i inj).trans ((occCost A i).trans eq)
  have e := inject126 h x n w
  have ft := trFree f
  have mt := (trTotal A).trans m
  have col (j) (mj : j ∈ row A i) : load I C (g j)+1=d (tr A) j :=
    G30.colLoad (i:=i) (Subset.refl _) inj mj
  have ul (b) (mb : b ∈ X) : 10 ≤ incid (I.image C) b ∧ incid (I.image C) b ≤11 := by
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mb
    rw [countImage e]
    have := col j mj
    have := band c a ft mt j
    omega
  have v : Hard X (I.image C) := by
    refine ⟨(card_image_of_injOn e).trans n,fun b mb => (ul b mb).1,fun b mb => (ul b mb).2,?_,?_⟩
    · intro b mb d' md ne
      obtain ⟨j,mj,rfl⟩ := mem_image.mp mb
      obtain ⟨k,mk,rfl⟩ := mem_image.mp md
      rw [pairImage e]
      have z := G30.colPair (A:=A) (i:=i) (Subset.refl _) inj mj mk
      have t := upperMeet c a ft mt k j (fun u => ne (congrArg g u.symm))
      change G30.pairLoad I C (g j) (g k)≤4
      change G30.pairLoad I C (g j) (g k)+1 = _ at z
      omega
    refine scoreImage h e L l (countLow c a f m).1 x ?_ ?_
    · unfold X
      rw [filter_image,card_image_of_injOn (inj.mono (filter_subset _ _)),
        filter_congr (q:=fun j => d (tr A) j=11) (by intro j mj;have := col j mj;omega),
        lowDegree c a f m i,di]
      decide
    intro b mb
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mb
    have z : L.filter (fun b => g j ∈ C b) =
        (row (tr A) j).filter fun b => d A b=11 := by
      ext b
      have hit : g j ∈ C b ↔ b ∈ row (tr A) j := by
        constructor
        · intro h0
          obtain ⟨u,mu,gu⟩ := mem_image.mp h0
          obtain rfl := inj (mem_inter.mp mu).1 mj gu
          simpa [row,tr] using (mem_inter.mp mu).2
        intro q
        exact mem_image_of_mem _ (mem_inter.mpr ⟨mj,by simpa [row,tr] using q⟩)
      simp [L,lowSet,hit,and_comm]
    have t := lowDegree c a ft mt j
    rw [show tr (tr A)=A from rfl] at t
    change (L.filter (fun b => g j ∈ C b)).card=_
    rw [z,t]
    have r := col j mj
    split_ifs <;> omega
  obtain ⟨B,p,wt,im,_⟩ := Mark.fixIndex h n
  refine ⟨X,B,p,x,wt.trans w,?_,by rw [im];exact v⟩
  intro j
  have z : B j ∈ I.image C := by rw [← im];exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨k,mk,eqk⟩ := mem_image.mp z
  rw [← eqk]
  unfold C G30.proj
  rw [card_image_of_injOn (inj.mono inter_subset_left)]
  exact upperMeet c a f m i k (mem_erase.mp mk).1.symm
#print axioms makeHard
end Best
