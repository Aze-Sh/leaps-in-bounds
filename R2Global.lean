import Earlier
open Finset Z
namespace R2
set_option maxHeartbeats 4000000
variable {n : ℕ}
def d (A : Mat n) (i : Fin n) := (row A i).card
def b (n : ℕ) := 4*(n-1)+60
def six (A : Mat n) (i : Fin n) := if d A i = 6 then 6 else 0
def adj (A : Mat n) (i : Fin n) :=
  ∑ j ∈ row A i, if d (tr A) j = 6 then 1 else 0
def money (A : Mat n) (i : Fin n) := d A i * (d A i-1) + b n
def bill (A : Mat n) (i : Fin n) := 15*d A i + cost A i
def pay (A : Mat n) (i : Fin n) := money A i + adj A i
def due (A : Mat n) (i : Fin n) := bill A i + six A i + 1

theorem adjSum (A : Mat n) : ∑ i, adj A i = ∑ j, six (tr A) j := by
  unfold adj row
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul]
  change d (tr A) j * _ = _
  unfold six
  split <;> simp_all

theorem balanceSum (A : Mat n) :
    (∑ i, due A i) + (∑ i, due (tr A) i) + 2*(n*b n)
    = (∑ i, pay A i) + (∑ i, pay (tr A) i) + 30*total A + 2*n := by
  have h : ∑ i, d (tr A) i = total A := trTotal A
  have v : ∑ i, d A i = total A := rfl
  simp only [due,bill,pay,money,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin,adjSum,h,v]
  rw [costSum A,costSum (tr A)]
  have e : tr (tr A) = A := rfl
  rw [e]
  unfold d
  ring

theorem nonneg (A : Mat n) (hn : 28 ≤ n) (hn' : n ≤ 30) (hf : Free A) (i : Fin n) :
    bill A i ≤ money A i := by
  have l := allBounds n hn hn' _ _ _ (packRow A hf i) (by simp)
  rw [one_mul,one_mul] at l
  exact l

theorem coarse (A : Mat n) (hn : 28 ≤ n) (hn' : n ≤ 30) (hf : Free A) (i : Fin n)
    (e : d A i ≤ 9 ∨ 14 ≤ d A i) :
    due A i ≤ pay A i ∧ (d A i ≠ 14 → due A i < pay A i) := by
  have pr := packRow A hf i
  have sz : (univ.erase i).card = n-1 := by simp
  have le : d A i ≤ 30 := (card_le_univ _).trans (by simpa)
  have num : n=28 ∨ n=29 ∨ n=30 := by omega
  unfold due pay bill money b six
  rcases e with lo|hi
  · have x := smallK pr lo
    rw [sz] at x
    change 3*cost A i ≤ (d A i).choose 3 + (n-1)*8 at x
    generalize d A i = k at lo x ⊢
    interval_cases k <;> norm_num [Nat.choose] at x ⊢ <;> constructor <;> intros <;> omega
  · have x := grow pr (show 13 ≤ (row A i).card from Nat.le_trans (by decide : 13 ≤ 14) hi)
      (fun _ _ p l => thirt p l (by omega) (by omega))
    rw [sz] at x
    change cost A i ≤ (n-1)*4+21+(d A i-13)*(((n-1)*4+21)/13) at x
    generalize d A i = k at hi le x ⊢
    interval_cases k <;> norm_num at x ⊢ <;> (first | omega | constructor <;> intros <;> omega)

-- Local search obligations only. They are hypotheses, not axioms.
theorem exactWeight (n k : ℕ) (ex : ZGoal n 3 k) :
    ∃ A : Mat n, Free A ∧ total A = k := by
  obtain ⟨A,h,t⟩ := ex
  have eq (r : Fin n) : ((List.finRange n).filter (A r)).length = (row A r).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter (A r))]
    congr 1
    ext c
    simp [row]
  simp_rw [eq] at t
  rw [← List.sum_toFinset _ (List.nodup_finRange n),show (List.finRange n).toFinset = univ by ext; simp] at t
  let E := univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = true)
  have ec : E.card = ∑ i, (row A i).card := by
    unfold E row
    simp only [card_filter,Fintype.sum_prod_type]
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq (show k ≤ E.card by rw [ec]; exact t)
  refine ⟨fun i j => decide ((i,j) ∈ T),?_,?_⟩
  · intro r c u v
    obtain ⟨i,j,ij⟩ := h r c (fun _ _ => @u _ _) (fun _ _ => @v _ _)
    refine ⟨i,j,decide_eq_false ?_⟩
    intro m
    have bad : A (r i) (c j) = true := (mem_filter.mp (sub m)).2
    simp [ij] at bad
  · rw [← card]
    have e : T = univ.filter (fun p : Fin n × Fin n => p ∈ T) := by ext; simp
    unfold total weight row
    conv => rhs;rw [e,card_filter,Fintype.sum_prod_type]
    simp only [card_filter, decide_eq_true_eq]

end R2
