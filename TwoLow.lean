import Pattern119
import Threshold308
open Finset Z R2
namespace Uneven
open Limit28 (imbalance under120 Safe amount size toFree)
open G28 (Pt Mat28)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8700
variable {A : Mat28}

def debt (A : Mat28) (i : Pt) := ∑ j ∈ row A i, (11-d (tr A) j)
def deficit (A : Mat28) := ∑ i, (11-d A i)
def External := ∀ v ∈ three, G28.Avoid 12 17 v

theorem twice (one : G28.Clears 12 120 16) (steps : Steps) (outside : External)
    (f : Free A) (m : 309≤total A) (i : Pt) (k : 12≤d A i) : 2≤debt A i := by
  by_contra! small
  have u : d A i-11 ≤ debt A i := imbalance one f m i k
  have eq : d A i=12 := by omega
  have v := under120 one f m i eq
  have lower := sum_le_sum (s:=row A i) (f:=fun _ => 10)
      (g:=fun j => (out A i j).card+(11-d (tr A) j)) (by
    intro j mj
    have l : (out A i j).card+1=d (tr A) j :=
      card_erase_add_one (show i ∈ row (tr A) j by simpa [row,tr] using mj)
    omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at lower
  change d A i*10 ≤ occ A i (row A i) + debt A i at lower
  rw [occCost] at lower
  have wt : cost A i=119 := by omega
  obtain ⟨X,I,B,h,sz,hi,t0,e,z,col⟩ := G28.tag A f i
  have hx := sz.trans eq
  have t := t0.trans wt
  have totalD : (∑ x ∈ X, (10-load I B x))=1 := by
    rw [e,sum_image (Fin.castSucc_injective _).injOn]
    refine Eq.trans (sum_congr (g:=fun j => 11-d (tr A) j) rfl ?_) (show debt A i=1 by omega)
    intro j mj
    have r := col j mj
    omega
  have lo (x) (mx : x ∈ X) : 9≤load I B x := by
    have l := single_le_sum (f:=fun a => 10-load I B a) (fun y _ => Nat.zero_le _) mx
    omega
  have up (x) (mx : x ∈ X) : load I B x≤10 := by
    have p : ∀ x ∈ X, 10 ≤ load I B x + (10-load I B x) := by intro y _;omega
    have a : (∑ _ ∈ X,10 : ℕ)=∑ x ∈ X,(load I B x+(10-load I B x)) := by
      rw [sum_add_distrib,totalD,loadTotal h.sub,t,sum_const,smul_eq_mul,hx]
    have q := (sum_eq_sum_iff_of_le p).mp a x mx
    omega
  obtain ⟨s,ms,r⟩ := cases119 steps h hx hi t lo up
  rw [e,z] at r
  have a := outside s ms A f i eq Fin.castSucc (Fin.castSucc_injective _).injOn r
  have b := splitMass A i (row A i)
  rw [eq,occCost,wt,show (row A i).card=12 from eq] at b
  omega

theorem each (one : G28.Clears 12 120 16) (steps : Steps) (outside : External)
    (f : Free A) (m : 309≤total A) : 2≤deficit (tr A) := by
  obtain ⟨i,hi⟩ : ∃ i,d A i≥12 := by
    by_contra! no
    have h := sum_le_sum (s:=univ) (f:=d A) (g:=fun _ => 11)
      (by intro i _; have := no i;omega)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
    change total A ≤ 28*11 at h
    omega
  exact (twice one steps outside f m i hi).trans (sum_le_sum_of_subset (subset_univ _))

theorem allSides (one : G28.Clears 12 120 16) (steps : Steps) (outside : External)
    (M : Mat28) (f : Safe M) (m : 309≤amount M) :
    2≤deficit M ∧ 2≤deficit (tr M) := by
  rw [size] at m
  have h := toFree _ f
  exact ⟨each (A:=tr M) one steps outside (trFree h) (by rw [trTotal];exact m), each one steps outside h m⟩

def restricted : Set ℕ :=
  {k | ∃ M : Mat28, Safe M ∧ deficit M≤1 ∧ amount M=k}

theorem maximum (one : G28.Clears 12 120 16) (steps : Steps) (outside : External) :
    IsGreatest restricted 308 := by
  obtain ⟨s,lo,x⟩ := Limit28.admissible
  refine ⟨⟨Limit28.example28,s,?_,x⟩,?_⟩
  · simp [deficit,Limit28.degreeExample]
  rintro k ⟨M,f,l,rfl⟩
  by_contra! g
  have := (allSides one steps outside M f g).1
  omega
#print axioms twice
#print axioms allSides
#print axioms maximum
end Uneven
