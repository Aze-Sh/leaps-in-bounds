import High5
open Finset Z R2
namespace F5
def get (A : M) (i : V) := ∑ x ∈ row A i, if low A i ∧ d (tr A) x=13 then 1 else 0
def give (A : M) (i : V) := ∑ x ∈ row A i, if low (tr A) x ∧ d A i=13 then 1 else 0
theorem exchange (A : M) : ∑ i, get A i = ∑ j, give (tr A) j := by
  unfold get give row
  simp_rw [sum_filter]
  rw [sum_comm]
  rfl

theorem receives (A : M) (f : Free A) (i : V) (l : low A i) : 2 ≤ get A i := by
  have t := sum_le_sum (s:=row A i) (f:=fun x => (out A i x).card)
    (g:=fun x => 11 + if low A i ∧ d (tr A) x=13 then 1 else 0) (by
      intro x mx
      have v := (highSmall f l mx).1
      have e : (out A i x).card+1=d (tr A) x :=
        card_erase_add_one (show i ∈ row (tr A) x by simpa [row,tr] using mx)
      split <;> grind)
  rw [sum_add_distrib,sum_const,smul_eq_mul,show (row A i).card=10 from l.1] at t
  change occ A i (row A i) ≤ 10*11 + get A i at t
  rw [occCost,l.2] at t
  omega

theorem gives (A : M) (f : Free A) (i : V) (nz : give A i ≠ 0) :
    2 * due A i + give A i ≤ 2 * pay A i := by
  have n := nz
  unfold give at n
  rw [← card_filter] at n
  obtain ⟨x,mx⟩ := card_pos.mp (Nat.pos_of_ne_zero n)
  obtain ⟨m,l,k⟩ := mem_filter.mp mx
  have t : cost A i ≤ 125 :=
    (highSmall (trFree f) l (show i ∈ row (tr A) x by simpa [row,tr] using m)).2 k
  have b : give A i ≤ 13 := by
    unfold give
    rw [← card_filter,← k]
    exact card_le_card (filter_subset _ _)
  simp [due,pay,money,bill,six,R2.b,k]
  omega

def Remaining (A : M) := ∀ i, 10 ≤ d A i → d A i ≤ 13 → bill A i = money A i →
  low A i ∨ (d A i = 11 ∧ ∃ x ∈ row A i, d (tr A) x=6)

theorem local29 (A : M) (f : Free A) (rest : Remaining A) (i : V) :
    2*due A i + give A i ≤ 2*pay A i + get A i := by
  by_cases nz : give A i ≠ 0
  · exact le_trans (gives A f i nz) (Nat.le_add_right _ _)
  by_cases far : d A i ≤ 9 ∨ 14 ≤ d A i
  · have := (coarse A (by decide) (by decide) f i far).1
    omega
  have t := nonneg A (by decide) (by decide) f i
  have s : six A i=0 := if_neg (by omega)
  unfold due pay
  by_cases eq : bill A i = money A i
  · rcases rest i (by omega) (by omega) eq with l|⟨_,x,m,k⟩
    · have := receives A f i l
      omega
    · have pos : 1 ≤ adj A i := by
        unfold adj;rw [← card_filter]
        exact card_pos.mpr ⟨x,mem_filter.mpr ⟨m,k⟩⟩
      omega
  omega

theorem finish29 (c : ∀ A : M, Free A → total A=331 → Remaining A) : Frozen29.Target := by
  intro ex
  obtain ⟨A,f,m⟩ := exactWeight 29 331 ex
  have a := sum_le_sum (s:=univ) (fun i _ => local29 A f (c A f m) i)
  have g := trFree f
  have b := sum_le_sum (s:=univ) (fun i _ => local29 (tr A) g (c _ g ((trTotal A).trans m)) i)
  simp only [sum_add_distrib,← mul_sum,exchange,show tr (tr A)=A from rfl] at a b
  have s := balanceSum A
  rw [m] at s
  norm_num [R2.b] at s
  have endIt {i j k l v w : ℕ} (h : 2*i+v ≤ 2*k+w)
      (g : 2*j+w ≤ 2*l+v) (z : i+j+9976=k+l+9930+58) : False := by omega
  exact endIt a b (by simpa using s)
end F5
