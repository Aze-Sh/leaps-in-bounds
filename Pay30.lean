import Initial30
open Finset Z R2
namespace G30
set_option maxHeartbeats 3000000
def get (A : M) (i : V) := ∑ x ∈ row A i, if low A i ∧ d (tr A) x=13 then 1 else 0
def give (A : M) (i : V) := ∑ x ∈ row A i, if low (tr A) x ∧ d A i=13 then 1 else 0
theorem exchange (A : M) : ∑ i, get A i = ∑ j, give (tr A) j := by
  unfold get give row
  simp_rw [sum_filter]
  rw [sum_comm]
  rfl

theorem receives (A : M) (f : Free A) (i : V) (l : low A i) : 6 ≤ get A i := by
  have t := sum_le_sum (s:=row A i) (f:=fun x => (out A i x).card)
    (g:=fun x => 11 + if low A i ∧ d (tr A) x=13 then 1 else 0) (by
      intro x mx
      have v := (around f l.1 mx (fun a ma => eqFour f l a (mem_erase.mp ma).1)).1
      have e : (out A i x).card+1=d (tr A) x :=
        card_erase_add_one (show i ∈ row (tr A) x by simpa [row,tr] using mx)
      split <;> grind)
  rw [sum_add_distrib,sum_const,smul_eq_mul,show (row A i).card=10 from l.1] at t
  change occ A i (row A i) ≤ 10*11 + get A i at t
  rw [occCost,l.2] at t
  omega

theorem gives (A : M) (f : Free A) (i : V) (nz : give A i ≠ 0) :
    2 * due A i + give A i < 2 * pay A i := by
  have n := nz
  unfold give at n
  rw [← card_filter] at n
  obtain ⟨x,mx⟩ := card_pos.mp (Nat.pos_of_ne_zero n)
  obtain ⟨m,l,k⟩ := mem_filter.mp mx
  have t : cost A i ≤ 129 :=
    (around (trFree f) l.1 (show i ∈ row (tr A) x by simpa [row,tr] using m) (fun a ma => eqFour (trFree f) l a (mem_erase.mp ma).1)).2 k
  have b : give A i ≤ 13 := by
    unfold give
    rw [← card_filter,← k]
    exact card_le_card (filter_subset _ _)
  simp [due,pay,money,bill,six,R2.b,k]
  omega


def left (A : M) (i : V) := 2*due A i + give A i
def right (A : M) (i : V) := 2*pay A i + get A i
theorem mainStep (A : M) (f : Free A) (mass : 349 ≤ total A) (i : V) : left A i ≤ right A i := by
  unfold left right
  by_cases nz : give A i ≠ 0
  · exact le_trans (gives A f i nz).le (Nat.le_add_right _ _)
  by_cases far : d A i ≤ 9 ∨ 14 ≤ d A i
  · have := (coarse A (by decide) (by decide) f i far).1
    omega
  have t := nonneg A (by decide) (by decide) f i
  have s : six A i=0 := if_neg (by omega)
  by_cases eq : bill A i = money A i
  · have z : d A i=10 ∨ d A i=11 ∨ d A i=12 ∨ d A i=13 := by omega
    unfold due pay
    unfold bill money R2.b at eq
    rcases z with k|k|k|k <;> rw [k] at eq
    · have l : low A i := ⟨k,by omega⟩
      have := receives A f i l
      unfold bill money R2.b
      rw [k];omega
    · obtain ⟨x,mx,v⟩ := no121 f k (by omega)
      have pos : 1 ≤ adj A i := by
        unfold adj;rw [← card_filter]
        exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mx,v⟩⟩
      unfold bill money R2.b
      rw [k];omega
    · have a := no128 f mass (i:=i) (by omega) (Subset.refl _) k
      rw [occCost] at a;omega
    · have a := no137 f mass (i:=i) (by omega) (Subset.refl _) k
      rw [occCost] at a;omega
  unfold due pay;omega

theorem balanced (A : M) : (∑ i, left A i) + (∑ i, left (tr A) i) + 21120 =
    (∑ i, right A i) + (∑ i, right (tr A) i) + 60*total A + 120 := by
  have x := balanceSum A
  norm_num [R2.b] at x
  simp only [left,right,sum_add_distrib,← mul_sum,exchange,show tr (tr A)=A from rfl]
  change (∑ i : V, due A i)+(∑ i : V, due (tr A) i)+10560 =
    (∑ i : V, pay A i)+(∑ i : V, pay (tr A) i)+30*total A+60 at x
  omega

theorem atMost350 (A : M) (f : Free A) : total A ≤ 350 := by
  by_contra! m
  have a := sum_le_sum (s:=univ) (fun i _ => mainStep A f (by omega) i)
  have b := sum_le_sum (s:=univ) (fun i _ => mainStep (tr A) (trFree f) (by rw [trTotal];omega) i)
  have z := balanced A
  omega

theorem same {A : M} (f : Free A) (m : total A=350) (i : V) : left A i = right A i := by
  have q := mainStep A f (by omega)
  by_contra ne
  have a := sum_lt_sum (s:=univ) (fun i _ => q i) ⟨i,mem_univ _,lt_of_le_of_ne (q i) ne⟩
  have b := sum_le_sum (s:=univ) (fun i _ => mainStep (tr A) (trFree f) (by rw [trTotal];omega) i)
  have z := balanced A
  omega

theorem dueEq {A : M} (f : Free A) (m : total A=350) (i : V) : due A i = pay A i := by
  have z := same f m i
  unfold left right at z
  have a : give A i=0 := by by_contra l;have := gives A f i l;omega
  have g : get A i=0 := by
    by_cases l : low A i
    · have s := receives A f i l
      obtain ⟨d,c⟩ := l
      simp only [due,bill,six,pay,money,R2.b,d,c] at z
      norm_num at z
      omega
    simp [get,l]
  omega

theorem min10 {A : M} (f : Free A) (m : total A=350) (i : V) : 10 ≤ d A i := by
  by_contra! low
  exact ((coarse A (by decide) (by decide) f i (Or.inl (by omega))).2 (by omega)).ne (dueEq f m i)

theorem one {A : M} (f : Free A) (m : total A=350) (i : V) :
    bill A i + 1 = money A i := by
  have z := dueEq f m i
  have lo := min10 f m i
  have s : six A i=0 := if_neg (by omega)
  have a : adj A i=0 := by
    apply sum_eq_zero
    intro j _
    have := min10 (trFree f) ((trTotal _).trans m) j
    exact if_neg (by omega)
  unfold due pay at z
  omega
#print axioms atMost350
#print axioms one
end G30
