import SomeSix
open Finset Z R2
namespace Best
open Mark (P M)
set_option maxHeartbeats 2200000
variable {A : M}
theorem max12 (cert : Cover10) (a : Better) (f : Free A) (m : total A=348) (i : P) : d A i≤12 := by
  have z := range a f m i
  by_contra! bad
  have k : d A i=13 := by omega
  have w := regularCost a f m i
  rw [k] at w
  have wt : cost A i=135 := by omega
  obtain ⟨g,inj⟩ := G30.chooseTag (show (row A i).card ≤ 29 from k.le.trans (by decide))
  let X := (row A i).image g
  let I := univ.erase i
  let B := G30.proj A (row A i) g
  have hp : Pack X I B := G30.projPack f (Subset.refl _) inj
  obtain ⟨C,h,cw,im,loads⟩ := Mark.fixIndex hp (by simp [I])
  have c : (univ : Finset F5.V).card=29 := by simp [F5.V]
  have sx : X.card=13 := (card_image_of_injOn inj).trans k
  have v : weight univ C = 135 := cw.trans ((G30.projWeight A i inj).trans ((occCost A i).trans wt))
  obtain ⟨j,mj,sz⟩ := someSix h sx c v
  have ft := trFree f
  have mt := (trTotal _).trans m
  have l (b) (mb : b ∈ row A i) : load univ C (g b)+1=d (tr A) b := by
    rw [loads]
    exact G30.colLoad (A:=A) (i:=i) (Subset.refl _) inj mb
  refine noHotSix h sx c v ?_ mj sz ?_
  · intro y my
    obtain ⟨b,mb,rfl⟩ := mem_image.mp my
    have := l b mb
    have := range a ft mt b
    omega
  intro y my
  obtain ⟨r,mr,eq⟩ := mem_image.mp (show C j ∈ I.image B by rw [← im];exact mem_image_of_mem _ mj)
  rw [← eq] at my sz
  unfold B G30.proj at my sz
  obtain ⟨b,mb,rfl⟩ := mem_image.mp my
  obtain ⟨bi,br⟩ := mem_inter.mp mb
  have col := l b bi
  by_contra! low
  have := range a ft mt b
  have d0 : d (tr A) b=10 := by omega
  have t := atTen cert a ft mt b d0 i (by simpa [row,tr] using bi)
    r (by simpa [row,tr] using br) (mem_erase.mp mr).1.symm
  rw [card_image_of_injOn (inj.mono inter_subset_left)] at sz
  change (row A i ∩ row A r).card≤5 at t
  omega

theorem band (cert : Cover10) (a : Better) (f : Free A) (m : total A=348) (i : P) :
    d A i=11 ∨ d A i=12 := by
  have z := range a f m i
  have c := max12 cert a f m i
  have b := sum_le_card_nsmul (row A i) (fun j => (out A i j).card) 11 (by
    intro j mj
    have h := max12 cert a (trFree f) ((trTotal _).trans m) j
    have v : (out A i j).card+1=d (tr A) j := card_erase_add_one
      (show i ∈ row (tr A) j by simpa [tr,row] using mj)
    omega)
  rw [smul_eq_mul] at b
  change occ A i (row A i) ≤ d A i*11 at b
  rw [occCost] at b
  have r := regularCost a f m i
  by_contra! bad
  have k : d A i=10 := by omega
  rw [k] at b r
  omega
#print axioms band
end Best
