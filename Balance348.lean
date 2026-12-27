import PayTen
open Finset Z R2
namespace Mark
set_option maxHeartbeats 2400000
variable {A : M} {i : P}
def Excl11 : Prop :=
  ∀ A : M, Free A → total A = 349 → ∀ i : P, d A i=11 → cost A i=120 →
    (∀ x ∈ row A i, 8 ≤ d (tr A) x) → False
def Excl12 : Prop :=
  ∀ A : M, Free A → total A = 349 → ∀ i : P, d A i=12 → cost A i=127 → False

theorem noPay (A : M) (i : P) (l : 8 ≤ d A i) (ne : d A i≠13) : send A i=0 := by
  unfold send
  apply sum_eq_zero
  intro x _
  have a : ¬ receives (tr A) x i := fun e => ne e.2.2.1
  simp [unit,show ¬ d A i≤7 by omega,a]

theorem giveThirteen (f : Free A) (k : d A i=13) :
    2*cost A i+send A i ≤ 270 := by
  have t := costLarge A f i (by omega)
  by_cases z : send A i=0
  · omega
  obtain ⟨x,m,r⟩ : ∃ x ∈ row A i, receives (tr A) x i := by
    by_contra! no
    apply z
    exact sum_eq_zero (by intro x mx;simp [unit,k,no x mx])
  have u : cost A i ≤129 := (G30.around (trFree f) r.1
    (show i ∈ row (tr A) x by simpa [tr,row] using m) r.2.2.2).2 k
  have cap (y) (my : y ∈ row A i) : unit A i y ≤ 1 := by simp [unit,k];split <;> simp
  by_cases all : ∀ y ∈ row A i, d (tr A) y=10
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
  have neg : ¬ receives (tr A) j i := fun e => ne e.1
  have q := sum_lt_sum cap ⟨j,mj,by simp [unit,k,neg]⟩
  rw [sum_const,smul_eq_mul,show (row A i).card=13 from k] at q
  change send A i < 13*1 at q
  omega

theorem rule (a : Excl11) (b : Excl12) (f : Free A) (m : total A=349) (i : P) :
    2*cost A i+30*d A i+send A i ≤ 2*(d A i*(d A i-1))+348+recv A i := by
  have pk := packRow A f i
  have c : (univ.erase i).card=29 := by simp
  by_cases lo : d A i ≤ 9
  · have v := smallK pk lo
    rw [c] at v
    change 3*cost A i ≤ (d A i).choose 3+29*8 at v
    have u : send A i ≤ d A i * 4 := by
      apply sum_le_card_nsmul (n:=4)
      intro j _
      unfold unit
      split_ifs <;> decide
    have g : 8 ≤ d A i → send A i=0 := fun l => noPay A i l (by omega)
    generalize d A i=k at lo v u g ⊢
    interval_cases k <;> norm_num [Nat.choose] at v u g ⊢ <;> omega
  by_cases q : d A i=13
  · have z := giveThirteen f q
    rw [q];omega
  rw [noPay A i (by omega) q,add_zero]
  have u := nonneg A (by decide) (by decide) f i
  unfold bill money R2.b at u
  by_cases ten : d A i=10
  · rw [ten]
    by_cases ge : 115 ≤ cost A i
    · have := lowPaid f ten ge;omega
    omega
  by_cases el : d A i=11
  · rw [el] at u ⊢
    by_cases v : ∃ x ∈ row A i, d (tr A) x ≤ 7
    · obtain ⟨x,mx,sm⟩ := v
      have z := single_le_sum (f:=fun x => unit (tr A) x i) (fun _ _ => Nat.zero_le _) mx
      change unit (tr A) x i ≤ recv A i at z
      rw [show unit (tr A) x i=4 from if_pos sm] at z
      omega
    push Not at v
    have n : cost A i ≠121 := by
      intro bad
      obtain ⟨x,mx,g⟩ := G30.no121 f el bad
      have := v _ mx
      omega
    have n2 : cost A i ≠120 := fun bad => a A f m i el bad v
    omega
  by_cases tw : d A i=12
  · have z := G30.no128 f m.ge (show d A i≤14 by omega) (Subset.refl _) tw
    rw [occCost] at z
    have v : cost A i≠127 := b A f m i tw
    rw [tw];omega
  have d0 : 14 ≤ d A i := by omega
  have v := costLarge A f i (by omega)
  have lim : d A i≤30 := (card_le_univ _).trans (by simp)
  generalize d A i=k at d0 v lim ⊢
  interval_cases k <;> norm_num at v ⊢ <;> omega

theorem sumRule (a : Excl11) (b : Excl12) (f : Free A) (m : total A=349) :
    2*(∑ i,cost A i)+30*349+(∑ i,send A i) ≤
    2*(∑ j,cost (tr A) j)+30*348+(∑ j,send (tr A) j) := by
  have t := sum_le_sum (s:=univ) (fun i _ => rule a b f m i)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,conserved] at t
  rw [costSum (tr A),← m]
  exact t

theorem finish (a : Excl11) (b : Excl12) : ¬ ZGoal 30 3 349 := by
  intro ex
  obtain ⟨A,f,m⟩ := exactWeight 30 349 ex
  have s := sumRule a b f m
  have t := sumRule a b (trFree f) ((trTotal A).trans m)
  rw [show tr (tr A)=A from rfl] at t
  omega
#print axioms finish
end Mark
