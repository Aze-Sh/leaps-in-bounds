import R2Projection
open Finset Z
namespace R2
variable {n : ℕ}
def out (A : Mat n) (i j : Fin n) := (row (tr A) j).erase i
def occ (A : Mat n) (i : Fin n) (S : Finset (Fin n)) :=
  ∑ j ∈ S, (out A i j).card
def extra (A : Mat n) (i : Fin n) (S : Finset (Fin n)) :=
  ∑ j ∈ Sᶜ, ((out A i j).card - 10)

theorem splitMass (A : Mat n) (i : Fin n) (S : Finset (Fin n)) :
    total A ≤ d A i + occ A i S + 10*(n-S.card) + extra A i S := by
  have e (j : Fin n) : (row (tr A) j).card =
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
  have t := sum_le_sum (s:=Sᶜ) (f:=fun j => (out A i j).card)
    (g:=fun j => 10+((out A i j).card-10)) (by intro j _; omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_compl,Fintype.card_fin] at t
  rw [E,← sum_add_sum_compl S]
  unfold occ extra
  omega

theorem occCost (A : Mat n) (i : Fin n) : occ A i (row A i) = cost A i := by
  unfold occ cost weight
  rw [← sumLoads]
  refine sum_congr rfl fun j mj => ?_
  have eq : (univ.erase i).filter (fun k => j ∈ row A i ∩ row A k) = out A i j := by
    ext k
    simp only [mem_filter,mem_inter,mj,true_and,out,mem_erase]
    simp [row,tr]
  simp only [mem_inter,mj,true_and] at eq
  rw [load,eq]

-- A finite search obligation. No assumption on total weight is used here.
-- It limits positive excess among exterior columns using only the marked
-- neighborhood and the free/overlap conditions.
def Local (n k w maxD need : ℕ) (guard : Mat n → Fin n → Prop) :=
  ∀ (A : Mat n), Free A → PairCap (tr A) → ∀ i, guard A i →
    ∀ S ⊆ row A i, S.card = k → d A i ≤ maxD → occ A i S = w → extra A i S < need

def noSix (A : Mat n) (i : Fin n) := ∀ j ∈ row A i, d (tr A) j ≠ 6
def anyLine (_ : Mat n) (_ : Fin n) := True
def Full (n k w need : ℕ) (g : Mat n → Fin n → Prop) := Local n k w k need g

theorem reject {A : Mat n} (i : Fin n) (f : Free A) (p : PairCap (tr A))
   {k w need : ℕ} {g : Mat n → Fin n → Prop} (c : Full n k w need g)
   (l : g A i) (a : d A i = k) (v : cost A i = w)
   (u : k+w+10*(n-k)+need ≤ total A) : False := by
  have x := c A f p i l _ (Subset.refl _) a a.le ((occCost A i).trans v)
  have y := splitMass A i (row A i)
  rw [occCost, v,show (row A i).card=k from a,a] at y
  omega

theorem rowBound (A : Mat n) (h : Free A) (i) (S : Finset (Fin n)) (sub : S ⊆ row A i) :
    Pack S (univ.erase i) (fun j => S ∩ row A j) := by
  refine ⟨fun _ _ => inter_subset_left, ?_⟩
  intro r hr t ht ne
  exact (card_le_card (inter_subset_inter (inter_subset_inter sub (Subset.refl _))
      (inter_subset_inter sub (Subset.refl _)))).trans ((packRow A h i).meet r hr t ht ne)

theorem occWeight (A : Mat n) (i : Fin n) (S : Finset (Fin n)) :
    occ A i S = weight (univ.erase i) (fun j => S ∩ row A j) := by
  have e (j : Fin n) : out A i j = (univ.erase i).filter (fun r => j ∈ row A r) := by
    ext r; simp [out,row,tr]
  unfold occ
  simp_rw [e]
  exact sumLoads S (univ.erase i) (row A)

end R2
