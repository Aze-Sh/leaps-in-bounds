import Coins339
open Finset Z R2
namespace Span
set_option maxHeartbeats 2400000
variable {A : Mat30} {i : V}
theorem collect (x) (mx : x ∈ row A i) (h : d (tr A) x≤7) : 4≤recv A i := by
  have u := single_le_sum (f:=fun x => coin (tr A) x i) (fun _ _ => Nat.zero_le _) mx
  change coin (tr A) x i ≤ recv A i at u
  rw [show coin (tr A) x i=4 from if_pos h] at u
  exact u

theorem give13 (f : Free A) (k : d A i=13) {m : ℕ} (base : 118≤m)
    (b : cost A i≤m+6)
    (low : ∀ x ∈ row A i, wants (tr A) x i → cost A i ≤ m) :
    2*cost A i+send A i ≤ 2*m+12 := by
  by_cases z : send A i=0
  · omega
  obtain ⟨x,mx,r⟩ : ∃ x ∈ row A i, wants (tr A) x i := by
    by_contra! no
    apply z
    exact sum_eq_zero (by intro x mx;simp [coin,k,no x mx])
  have u := low x mx r
  have cap (y) (my : y ∈ row A i) : coin A i y ≤ 1 := by simp [coin,k];split <;> simp
  by_cases all : ∀ y ∈ row A i,d (tr A) y=10
  · have v := sum_congr (s₁:=row A i) rfl (f:=fun y => (out A i y).card)
      (g:=fun _ => 9) (by
        intro y my
        have e : (out A i y).card+1=d (tr A) y :=
          card_erase_add_one (show i ∈ row (tr A) y by simpa [tr,row] using my)
        have := all y my
        omega)
    have q := sum_le_sum cap
    rw [sum_const,smul_eq_mul,show (row A i).card=13 from k] at v q
    change occ A i (row A i) = 13*9 at v
    rw [occCost] at v
    change send A i ≤ 13*1 at q
    omega
  push Not at all
  obtain ⟨j,mj,ne⟩ := all
  have neg : ¬ wants (tr A) j i := fun e => ne e.1
  have q := sum_lt_sum cap ⟨j,mj,by simp [coin,k,neg]⟩
  rw [sum_const,smul_eq_mul,show (row A i).card=13 from k] at q
  change send A i < 13*1 at q
  omega

theorem receive10 (f : Free A) (a : Blank A) (ne : i≠dummy)
    (k : d A i=10) (w : cost A i=112) : 1≤recv A i := by
  obtain ⟨g,inj⟩ := G30.chooseTag (show (row A i).card ≤ 29 from k.le.trans (by decide))
  obtain ⟨J,C,h,jc,wt,e,_⟩ := tag f a ne inj
  have sm := Sharp.tenHard h ((card_image_of_injOn inj).trans k) jc (by omega)
  have eq (j) (mj : j ∈ J) : (C j).card=4 := by
    by_contra bad
    have u := sum_lt_sum sm ⟨j,mj,lt_of_le_of_ne (sm _ mj) bad⟩
    rw [sum_const,smul_eq_mul,jc] at u
    change weight J C < 28*4 at u
    omega
  obtain ⟨x,mx,high⟩ : ∃ x ∈ row A i, 13 ≤ d (tr A) x := by
    by_contra! no
    have t := sum_le_card_nsmul (row A i) (fun x => (out A i x).card) 11 (by
      intro x mx
      have b : (out A i x).card+1=d (tr A) x :=
        card_erase_add_one (show i ∈ row (tr A) x by simpa [tr,row] using mx)
      have := no _ mx
      omega)
    rw [smul_eq_mul,show (row A i).card=10 from k] at t
    change occ A i (row A i) ≤ 10*11 at t
    rw [occCost,w] at t
    omega
  have all (j) (mj : j ∈ (row (tr A) x).erase i) : (row A i ∩ row A j).card=4 := by
    obtain ⟨ji,m⟩ := mem_erase.mp mj
    have js : j ∈ source i := mem_erase.mpr ⟨ne_of_mem_of_not_mem m (noDummy a _),
      mem_erase.mpr ⟨ji,mem_univ _⟩⟩
    have t : (row A i ∩ row A j).image g ∈ J.image C := by
      rw [e]
      exact mem_image.mpr ⟨j,js,rfl⟩
    obtain ⟨u,mu,ex⟩ := mem_image.mp t
    rw [← card_image_of_injOn (inj.mono (show (↑(row A i ∩ row A j) : Set V) ⊆ ↑(row A i) from inter_subset_left)),← ex,eq u mu]
  have cap := (G30.around f k mx all).1
  have req : wants A i x := ⟨k,by omega,all⟩
  have z := single_le_sum (f:=fun x => coin (tr A) x i) (fun _ _ => Nat.zero_le _) mx
  change coin (tr A) x i ≤ recv A i at z
  rw [show coin (tr A) x i=1 by simp [coin,show tr (tr A)=A by rfl,req,show d (tr A) x=13 by omega]] at z
  exact z
#print axioms receive10
end Span
