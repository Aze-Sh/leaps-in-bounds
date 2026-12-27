import Frame
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}
theorem fiveBound (h : Pack X I B) (k : X.card ≤ 12)
    (size : ∀ i ∈ I, (B i).card = 5) : I.card ≤ X.card := by
  let v (i : I) (x : X) : ℚ := if x.val ∈ B i then 1 else 0
  have val (i j : I) : (∑ x : X, v i x * v j x) = ((B i ∩ B j).card : ℚ) := by
    let S : Finset X := univ.filter fun x => x.val ∈ B i ∧ x.val ∈ B j
    have eq : S.image Subtype.val = B i ∩ B j := by
      ext x
      simp [S]
      exact fun hi _ => h.sub i i.property hi
    rw [← eq,card_image_of_injective _ Subtype.val_injective]
    unfold S
    rw [card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro x _
    unfold v
    split_ifs <;> simp_all only [Nat.cast_zero,Nat.cast_one,mul_one,one_mul,mul_zero,zero_mul] <;> tauto
  have vs (i : I) : (∑ x : X, v i x) = 5 := by
    have p := val i i
    rw [inter_self,size _ i.property] at p
    have q (x : X) : v i x * v i x = v i x := by simp [v]
    simpa only [q,Nat.cast_ofNat] using p
  have lin : LinearIndependent ℚ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg a
    let w (f : I → ℚ) (x : X) := ∑ i, f i * v i x
    have wg (x : X) : w g x = 0 := by
      simpa [w,Finset.sum_apply] using congrFun hg x
    have ws (f : I → ℚ) : (∑ x : X, w f x) = (∑ i, f i)*5 := by
      unfold w
      rw [sum_comm,sum_mul]
      exact sum_congr rfl fun i _ => by rw [← mul_sum,vs]
    have gs : ∑ i, g i = 0 := by
      have e := ws g
      simp [wg] at e
      exact e
    have ww (f : I → ℚ) : (∑ x : X, w f x ^ 2) =
        ∑ i, ∑ j, f i * f j * ((B i ∩ B j).card : ℚ) := by
      simp_rw [← val, mul_sum]
      unfold w
      simp_rw [sq, sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring
    let b (i : I) := |g i|
    let T := ∑ i, b i
    have est (i j : I) :
        b i*b j*((B i ∩ B j).card : ℚ) - g i*g j*((B i ∩ B j).card : ℚ)
        ≤ (b i*b j-g i*g j)*2 := by
      have u : 0 ≤ b i*b j-g i*g j := by
        unfold b
        rw [← abs_mul]
        exact sub_nonneg.mpr (le_abs_self _)
      rw [← sub_mul]
      by_cases e : i=j
      · subst j
        simp [b,← sq_abs,← sq]
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.meet _ i.property _ j.property (fun m => e (Subtype.ext m))) u
    have upper : (∑ x : X, w b x ^ 2) ≤ T*T*2 := by
      have e := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => est i j
      simp only [sum_sub_distrib,← sum_mul,← mul_sum] at e
      rw [← ww, ← ww] at e
      rw [gs] at e
      simpa [wg,T] using e
    by_contra bad
    have tp : 0 < T := sum_pos' (fun i _ => abs_nonneg _) ⟨a,mem_univ _,abs_pos.mpr bad⟩
    have bot := sum_nonneg (s:=univ) (fun x _ => sq_nonneg (12*w b x - 5*T))
    have form (x : X) : (12*w b x - 5*T)^2 = 144*(w b x)^2 - 120*T*w b x + 25*T^2 := by ring
    simp only [form,sum_add_distrib,sum_sub_distrib,← mul_sum,ws,sum_const,card_univ,
      Fintype.card_coe,nsmul_eq_mul] at bot
    have q : (X.card : ℚ) * (25*T^2) ≤ 12 * (25*T^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast k) (by positivity)
    change 0 ≤ 144 * _ - 120 * T * (T * 5) + _ at bot
    nlinarith [sq_pos_of_pos tp]
  simpa [Module.finrank_pi] using lin.fintype_card_le_finrank
end Z
