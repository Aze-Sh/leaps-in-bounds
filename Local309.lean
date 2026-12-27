import Global28
open Finset Z R2
namespace Limit28
open G28 (Mat28 Pt Clears tag)
set_option maxHeartbeats 2400000
variable {A : Mat28}

theorem under120 (cert : Clears 12 120 16) (f : Free A) (m : 309 ≤ total A) (i : Pt)
    (k : d A i=12) : cost A i ≤119 := by
  obtain ⟨cat,c,all⟩ := cert
  obtain ⟨X,I,B,h,sz,hi,t0,e,u,g⟩ := tag A f i
  have lim := (tw h (sz.trans k) (by omega) (by omega)).1
  by_contra! bad
  have z : cost A i=120 := by omega
  obtain ⟨s,ms,p⟩ := c _ _ _ h (sz.trans k) hi (t0.trans z) (by intro g;omega)
  rw [e,u] at p
  have a := all s ms A f i k Fin.castSucc (Fin.castSucc_injective _).injOn p
  have v := splitMass A i (row A i)
  rw [k,occCost,z,show (row A i).card=12 from k] at v
  omega

theorem imbalance (cert : Clears 12 120 16) (f : Free A) (m : 309≤total A)
    (i : Pt) (k : 12≤d A i) : ∑ j ∈ row A i, (11-d (tr A) j) ≥ d A i-11 := by
  have q := sum_le_sum (s:=row A i) (f:=fun _ => 10)
      (g:=fun j => (out A i j).card+(11-d (tr A) j)) (by
    intro j mj
    have l : (out A i j).card+1=d (tr A) j :=
      card_erase_add_one (show i ∈ row (tr A) j by simpa [row,tr] using mj)
    omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at q
  change d A i*10 ≤ occ A i (row A i) + _ at q
  rw [occCost] at q
  by_cases t : d A i=12
  · have := under120 cert f m i t
    omega
  obtain ⟨X,I,B,h,sz,hi,wt,_⟩ := tag A f i
  have u := grow h (u:=128) (show 13 ≤ X.card by omega)
    (fun _ _ p hx => G28.bound13 p hx hi)
  rw [wt,sz] at u
  omega

theorem highLow (cert : Clears 12 120 16) (f : Free A) (m : 309≤total A)
    (i : Pt) (k : 12≤d A i) : ∃ j ∈ row A i, d (tr A) j≤10 := by
  have p := imbalance cert f m i k
  by_contra! no
  rw [sum_eq_zero (s:=row A i) (f:=fun j => 11-d (tr A) j) (by intro j mj; have := no j mj;omega)] at p
  omega

theorem minimum (cert : Clears 12 120 16) (f : Free A) (lo : ∀ i,11≤d A i) :
    total A=308 ∧ ∀ i, d A i=11 := by
  have up : total A≤308 := by
    by_contra! large
    have t : ∀ j, d (tr A) j ≤11 := by
      intro j
      by_contra! k
      obtain ⟨i,_,w⟩ := highLow cert (trFree f) (by rw [trTotal];omega) j k
      change d A i≤10 at w
      have := lo i
      omega
    have a := sum_le_sum (s:=univ) (g:=fun _ => 11) (fun j _ => t j)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at a
    change total (tr A)≤28*11 at a
    rw [trTotal] at a
    omega
  have b : (∑ _ : Pt,11:ℕ)=308 := by simp
  have a := sum_le_sum (s:=univ) (fun i _ => lo i)
  change _ ≤ total A at a
  have exactW := le_antisymm up (b ▸ a)
  have same := (sum_eq_sum_iff_of_le (s:=univ) (fun i _ => lo i)).mp (b.trans exactW.symm)
  exact ⟨exactW, fun i => (same _ (mem_univ i)).symm⟩
#print axioms under120
#print axioms highLow
#print axioms minimum
end Limit28
