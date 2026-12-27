import Low5
open Finset Z R2
namespace F5
abbrev M := Mat 29
abbrev V := Fin 29
def low (A : M) (i : V) : Prop := d A i=10 ∧ cost A i=112
instance (A : M) (i : V) : Decidable (low A i) := by unfold low;infer_instance

theorem eqFour {A : M} (f : Free A) {i : V} (l : low A i) (j : V) (ne : j≠i) :
    (row A i ∩ row A j).card=4 := by
  obtain ⟨a,b⟩ := l
  have q := packRow A f i
  let I := univ.erase i
  let B k := row A i ∩ row A k
  have c : I.card=28 := by simp [I]
  have e : weight I B=112 := b
  have u (k) (mk : k ∈ I) : (B k).card ≤ 5 := by
    by_contra! bad
    have w := wide q (by change (row A i).card=10 at a;omega) (by change 25 ≤ I.card;omega) mk bad
      (by change d A i - (B k).card ≤ 7;omega)
    have v := card_le_card (q.sub k mk)
    change (B k).card ≤ d A i at v
    change 14*weight I B ≤ 14*(B k).card+(I.card-1)*50+
      3*((B k).card*(d A i-(B k).card).choose 2)+2*(d A i-(B k).card).choose 3 at w
    rw [e,c,a] at w
    rw [a] at v
    generalize (B k).card=m at w bad v
    interval_cases m <;> norm_num [Nat.choose] at w
  have h := tenEq29 q a c u e
  have mj : j ∈ I := mem_erase.mpr ⟨ne,mem_univ _⟩
  have t := sum_le_card_nsmul (I.erase j) (fun k => (B k).card) 4
    (fun k mk => h k (mem_erase.mp mk).2)
  rw [smul_eq_mul,card_erase_of_mem mj,c] at t
  unfold weight at e
  rw [← add_sum_erase _ _ mj] at e
  exact le_antisymm (h j mj) (by change 4 ≤ (B j).card;omega)

theorem highSmall {A : M} (f : Free A) {i x : V} (l : low A i) (m : x ∈ row A i) :
    d (tr A) x ≤ 13 ∧ (d (tr A) x=13 → cost (tr A) x ≤ 125) := by
  let X := (row (tr A) x).erase i
  let I := univ.erase x
  let B j := X ∩ row (tr A) j
  let L := (row A i).erase x
  have sub : L ⊆ I := erase_subset_erase _ (subset_univ _)
  have lc : L.card=9 := by unfold L; rw [card_erase_of_mem m,show (row A i).card=10 from l.1]
  have mx : i ∈ row (tr A) x := by simpa [row,tr] using m
  have xc : X.card+1=d (tr A) x := card_erase_add_one mx
  have h : Pack X I B := rowBound _ (trFree f) _ _ (erase_subset _ _)
  have loads (y) (my : y ∈ X) : load L B y=3 := by
    obtain ⟨ne,inc⟩ := mem_erase.mp my
    have t := eqFour f l y ne
    have e : L.filter (y ∈ B ·) = (row A i ∩ row A y).erase x := by
      ext z
      simp only [L,B,mem_filter,mem_inter,mem_erase,my,true_and]
      simp [row,tr,and_assoc]
    rw [load,e,card_erase_of_mem (mem_inter.mpr ⟨m,by simpa [row,tr] using inc⟩),t]
  have lin (j) (mj : j ∈ L) (k) (mk : k ∈ L) (ne : j≠k) :
      (B j ∩ B k).card ≤ 1 := by
    let C r := row (tr A) x ∩ row (tr A) r
    have t : (C j ∩ C k).card ≤ 2 := (packRow (tr A) (trFree f) x).meet j (sub mj) k (sub mk) ne
    have inC (r) (mr : r ∈ L) : i ∈ C r :=
      mem_inter.mpr ⟨mx,by simpa [row,tr] using (mem_erase.mp mr).2⟩
    have e : B j ∩ B k = (C j ∩ C k).erase i := by
      ext z;simp only [B,C,X,mem_inter,mem_erase];tauto
    rw [e,card_erase_of_mem (mem_inter.mpr ⟨inC j mj,inC k mk⟩)]
    omega
  have small (j) (mj : j ∈ L) : (B j).card ≤ 4 := by
    have a := sum_le_card_nsmul (L.erase j) (fun k => (B j ∩ B k).card) 1
      (fun k mk => lin j mj k (mem_erase.mp mk).2 (mem_erase.mp mk).1.symm)
    rw [smul_eq_mul,card_erase_of_mem mj,lc] at a
    have s := sum_congr (s₁:=B j) rfl (fun y my => loads y (h.sub j (sub mj) my))
    rw [sumLoads,← add_sum_erase _ _ mj,inter_self,sum_const,smul_eq_mul] at s
    omega
  have t := sum_congr (s₁:=X) rfl loads
  rw [loadTotal (fun j mj => h.sub j (sub mj)),sum_const,smul_eq_mul] at t
  have a := sum_le_card_nsmul L (fun j => (B j).card) 4 small
  rw [smul_eq_mul,lc] at a
  unfold weight at t
  have ax : X.card * 3 ≤ 36 := t ▸ a
  have xx : X.card ≤ 12 := by omega
  refine ⟨by omega,fun k => ?_⟩
  have four (j) (mj : j ∈ L) : (B j).card=4 := by
    have u := sum_le_card_nsmul (L.erase j) (fun k => (B k).card) 4
      (fun k mk => small k (mem_erase.mp mk).2)
    rw [smul_eq_mul,card_erase_of_mem mj,lc] at u
    rw [← add_sum_erase _ _ mj] at t
    have := small j mj
    omega
  have b := nineBudget h (by omega) sub lc four lin
  have ic : I.card=28 := by simp [I]
  have w : weight I B + 9 = cost (tr A) x := by
    rw [← occCost,occ,← add_sum_erase (row (tr A) x) (fun j => (out (tr A) x j).card) mx]
    have r : (out (tr A) x i).card = 9 := lc
    have y : weight I B = occ (tr A) x X := (occWeight _ _ _).symm
    rw [r,y,Nat.add_comm]
    rfl
  omega
end F5
