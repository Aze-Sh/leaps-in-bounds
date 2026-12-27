import Bridge310
import Local309
open Finset Z R2 D310
namespace Thin310
set_option maxHeartbeats 1800000
set_option maxRecDepth 13000
variable {A : M} {i j : P}

theorem belowFour (f : Free A) (k : d A i=10) (v : 107≤cost A i)
    (j : P) (ne : j≠i) : (row A i ∩ row A j).card≤4 := by
  obtain ⟨X,I,B,h,sz,hi,t,_,im,_⟩ := G28.tag A f i
  have sm := Sharp.tenThreshold310 h (sz.trans k) (by omega) (by omega)
  have r : (row A i ∩ row A j).image Fin.castSucc∈I.image B := by
    rw [im]
    exact mem_image_of_mem _ (mem_erase.mpr ⟨ne,mem_univ _⟩)
  obtain ⟨u,mu,eq⟩ := mem_image.mp r
  have a := sm _ mu
  rw [eq,card_image_of_injective _ (Fin.castSucc_injective _)] at a
  exact a

theorem donors (f : Free A) : ∀ i j,j∈row A i → 13≤d A i →
    d (tr A) j=10 → 107≤cost (tr A) j → d A i=13 ∧ cost A i≤123 := by
  intro i j inc high low value
  let X := (row A i).erase j
  let J := univ.erase i
  let B r := X ∩ row A r
  let L := (row (tr A) j).erase i
  have ji : i∈row (tr A) j := by simpa [row,tr] using inc
  have xc : X.card+1=d A i := card_erase_add_one inc
  have lc : L.card=9 := by unfold L;rw [card_erase_of_mem ji,show (row (tr A) j).card=10 from low]
  have sub : L⊆J := erase_subset_erase _ (subset_univ _)
  have h : Pack X J B := rowBound _ f _ _ (erase_subset _ _)
  have lin (r) (mr : r∈L) (s) (ms : s∈L) (ne : r≠s) :
      (B r ∩ B s).card≤1 := by
    let D u := row A i ∩ row A u
    have t : (D r ∩ D s).card≤2 := (packRow _ f i).meet r (sub mr) s (sub ms) ne
    have m (u) (mu : u∈L) : j∈D u :=
      mem_inter.mpr ⟨inc,by simpa [row,tr] using (mem_erase.mp mu).2⟩
    have e : B r ∩ B s=(D r ∩ D s).erase j := by
      ext x
      simp only [B,D,X,mem_inter,mem_erase]
      tauto
    rw [e,card_erase_of_mem (mem_inter.mpr ⟨m r mr,m s ms⟩)]
    omega
  let I := univ.erase j
  let cross u := (row (tr A) j ∩ row (tr A) u).card
  have four (u) (mu : u∈I) : cross u≤4 := belowFour (trFree f) low value u (mem_erase.mp mu).1
  have one := sum_congr (s₁:=I) rfl (fun u mu => Nat.add_sub_of_le (four u mu))
  rw [sum_add_distrib,sum_const,smul_eq_mul,show I.card=27 by simp [I]] at one
  change cost (tr A) j + (∑ u∈I, (4-cross u))=27*4 at one
  have xu : X⊆I := erase_subset_erase _ (subset_univ _)
  have loads (u) (mu : u∈X) : load L B u+1=cross u := by
    obtain ⟨_,uu⟩ := mem_erase.mp mu
    have e : L.filter (u∈B ·)=(row (tr A) j ∩ row (tr A) u).erase i := by
      ext x
      simp only [L,B,mem_filter,mem_erase,mem_inter,mu,true_and]
      simp [row,tr,and_assoc]
    rw [load,e]
    exact card_erase_add_one (mem_inter.mpr ⟨ji,by simpa [row,tr] using uu⟩)
  have sm (u) (mu : u∈X) : load L B u≤3 := by
    have h := loads u mu
    have e := four u (xu mu)
    omega
  have near : 3*X.card≤weight L B+1 := by
    have z := sum_congr (s₁:=X) rfl (fun u mu =>
      show load L B u+(4-cross u)=3 by have := sm u mu;have := loads u mu;omega)
    rw [sum_add_distrib,loadTotal (fun r mr=>h.sub r (sub mr)),sum_const,smul_eq_mul] at z
    have e : (∑ u∈X,(4-cross u))≤∑ u∈I,(4-cross u) := sum_le_sum_of_subset xu
    omega
  obtain ⟨xx,wgt⟩ := nearNine h (by omega) sub lc lin sm near
  rw [show J.card=27 by simp [J]] at wgt
  have eq : cost A i=9+weight J B := by
    rw [←occCost,occ,←add_sum_erase (row A i) (fun a=>(out A i a).card) inc,
       show (out A i j).card=9 from lc]
    exact congrArg (fun v=>9+v) (occWeight A i X)
  omega


#print axioms donors
end Thin310
