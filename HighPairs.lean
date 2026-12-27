import Band348
open Finset Z R2
namespace Best
open Mark (P M)
set_option maxHeartbeats 3300000
variable {A : M}

def lowSet (A : M) := univ.filter (fun i => d A i=11)
def profile (A : M) (i : P) := if d A i=11 then 3 else 4

theorem countLow (c : Cover10) (a : Better) (f : Free A) (m : total A=348) :
    (lowSet A).card=12 ∧ (∑ i,profile A i)=108 := by
  have s := sum_congr (s₁:=univ) (f:=fun i => d A i + if d A i=11 then 1 else 0)
    (g:=fun _ => 12) rfl (by intro i _;have := band c a f m i;split <;> omega)
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at s
  change total A + (lowSet A).card=30*12 at s
  have w := sum_congr (s₁:=univ) (f:=fun i => profile A i + if d A i=11 then 1 else 0)
    (g:=fun _ => 4) rfl (by intro i _;unfold profile;split <;> omega)
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at w
  change (∑ i,profile A i)+(lowSet A).card=30*4 at w
  omega

theorem lowDegree (c : Cover10) (a : Better) (f : Free A) (m : total A=348) (i : P) :
    ((row A i).filter fun j => d (tr A) j=11).card =
      if d A i=11 then 2 else 6 := by
  have mt := (trTotal A).trans m
  have s := sum_congr (s₁:=row A i) rfl
    (f:=fun j => (out A i j).card+if d (tr A) j=11 then 1 else 0)
    (g:=fun _ => 11) (by
      intro j mj
      have h := band c a (trFree f) mt j
      have e : (out A i j).card+1=d (tr A) j :=
        card_erase_add_one (show i ∈ row (tr A) j by simpa [tr,row] using mj)
      split <;> omega)
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul] at s
  change occ A i (row A i)+((row A i).filter fun j => d (tr A) j=11).card=d A i*11 at s
  rw [occCost] at s
  have v := regularCost a f m i
  rcases band c a f m i with z|z <;> rw [z] at s v ⊢ <;> norm_num <;> omega

theorem colSum (c : Cover10) (a : Better) (f : Free A) (m : total A=348) (x : P) :
    ∑ j ∈ univ with x ∈ row A j,profile A j = 42 := by
  have eq : (univ.filter (fun j => x ∈ row A j))=row (tr A) x := by ext;simp [row,tr]
  rw [eq]
  have s := sum_congr (s₁:=row (tr A) x) rfl
    (f:=fun i => profile A i + if d A i=11 then 1 else 0)
    (g:=fun _ => 4) (by intro i _;unfold profile;split <;> omega)
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul] at s
  have mt := (trTotal A).trans m
  have q := lowDegree c a (trFree f) mt x
  rw [show tr (tr A)=A from rfl] at q
  rw [q] at s
  change _ + _ = d (tr A) x*4 at s
  rcases band c a (trFree f) mt x with t|t <;> rw [t] at s <;> norm_num at s <;> omega

theorem upperMeet (c : Cover10) (a : Better) (f : Free A) (m : total A=348)
    (i j : P) (ne : i≠j) : (row A i ∩ row A j).card≤5 := by
  let S := row A i ∩ row A j
  have t := sum_congr (s₁:=S) rfl (fun x _ => colSum c a f m x)
  rw [Mark.sumAcross,sum_const,smul_eq_mul] at t
  by_contra! big
  change 5<S.card at big
  have v := sum_le_sum (s:=univ) (f:=fun r => (row A r ∩ S).card*profile A r)
    (g:=fun r => 2*profile A r+(if r=i then 4*(S.card-2) else 0)+(if r=j then 4*(S.card-2) else 0)) (by
       intro r _
       by_cases ri : r=i
       · have le : (row A r ∩ S).card ≤ S.card := card_le_card inter_subset_right
         unfold profile
         split_ifs <;> first | omega | grind
       by_cases rj : r=j
       · have le : (row A r ∩ S).card ≤ S.card := card_le_card inter_subset_right
         unfold profile
         split_ifs <;> first | omega | grind
       have cap := (packRow A f i).meet j (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)
         r (mem_erase.mpr ⟨ri,mem_univ _⟩) (Ne.symm rj)
       have sub : row A r ∩ S ⊆ (row A i ∩ row A j) ∩ (row A i ∩ row A r) :=
         fun x mx => mem_inter.mpr ⟨(mem_inter.mp mx).2,mem_inter.mpr
          ⟨(mem_inter.mp (mem_inter.mp mx).2).1,(mem_inter.mp mx).1⟩⟩
       have q := (card_le_card sub).trans cap
       exact (Nat.mul_le_mul_right _ q).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,(countLow c a f m).2,
    sum_ite_eq',sum_ite_eq',if_pos (mem_univ _),if_pos (mem_univ _),t] at v
  omega
#print axioms upperMeet
end Best
