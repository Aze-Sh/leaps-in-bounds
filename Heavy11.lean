import Anchor11
import Out28
import Upper28
import Routes28
open Finset Z R2 G28
open F5 (Bucket Bins Present pop conflicts has3)
open Even (Legal Firm Reward)
namespace Bit11
set_option maxHeartbeats 700000
set_option maxRecDepth 12000
variable {D Y : Bucket} {A : Mat28} {i : Pt}
def loaded (D : Bucket) : Bool :=
  decide D.Nodup && decide (D.length=11) && D.all (fun z=>decide (z<2^27 ∧ 10≤pop z 28))

theorem markInj {e : ℕ→Pt} (inj : Set.InjOn e (↑(range 27) : Set ℕ))
    {u v : ℕ} (hu : u<2^27) (hv : v<2^27)
    (eq : (mask u).image e=(mask v).image e) : u=v := by
  apply Nat.eq_of_testBit_eq
  intro a
  by_cases small : a<27
  · have mem (t : ℕ) : e a ∈ (mask t).image e ↔ t.testBit a=true := by
      constructor
      · intro hit
        obtain ⟨b,mb,p⟩ := mem_image.mp hit
        obtain ⟨d,z⟩ := mem_filter.mp mb
        have q := inj d (mem_range.mpr small) p
        exact q ▸ z
      intro h
      exact mem_image_of_mem e (mem_filter.mpr ⟨mem_range.mpr small,h⟩)
    have t := mem u
    rw [eq,mem v] at t
    exact Bool.eq_iff_iff.mpr t.symm
  have big : 2^27≤(2:ℕ)^a := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (hu.trans_le big),Nat.testBit_lt_two_pow (hv.trans_le big)]

theorem markedHigh (warm : loaded D) (k : (row A i).card=11)
    {e : ℕ→Pt} (inj : Set.InjOn e (↑(range 27) : Set ℕ))
    (inc : ∀ z∈D,∃ j∈row A i,(mask z).image e=out A i j) :
    ∀ j∈row A i,11≤d (tr A) j := by
  simp only [loaded,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at warm
  obtain ⟨⟨nd,len⟩,lo⟩ := warm
  choose! f mf eq using inc
  have one : Set.InjOn f (↑D.toFinset : Set ℕ) := by
    intro u mu v mv same
    have a := List.mem_toFinset.mp mu
    have b := List.mem_toFinset.mp mv
    apply markInj inj (lo _ a).1 (lo _ b).1
    rw [eq u a,eq v b,same]
  have full : D.toFinset.image f=row A i := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun x mx=>mf _ (List.mem_toFinset.mp mx))
    rw [card_image_of_injOn one,List.toFinset_card_of_nodup nd,len,k]
  intro j mj
  rw [←full] at mj
  obtain ⟨x,mx,rfl⟩ := mem_image.mp mj
  have m := List.mem_toFinset.mp mx
  have l := (lo _ m).2
  rw [F5.popMask,masksEq (lo _ m).1,←card_image_of_injOn
      (inj.mono (show (mask x)⊆range 27 from filter_subset _ _)),eq _ m] at l
  have p : i∈row (tr A) (f x) := by simpa [row,tr] using mf _ m
  have w : (out A i (f x)).card+1=d (tr A) (f x) := card_erase_add_one p
  omega

theorem needTall (k : d A i=11) (wt : cost A i=113) (m : total A=311)
    (deficit : 2≤∑ j,(11-d (tr A) j)) (good : ∀ j∈row A i,11≤d (tr A) j) :
    ∃ j∈(row A i)ᶜ, 12≤(out A i j).card := by
  obtain ⟨x,low⟩ : ∃ x,d (tr A) x<11 := by
    by_contra! no
    have t := sum_eq_zero (s:=univ) (f:=fun j=>11-d (tr A) j)
      (fun j _=>Nat.sub_eq_zero_of_le (no _))
    omega
  have nx : x∈(row A i)ᶜ := mem_compl.mpr (fun hx=>low.not_ge (good _ hx))
  have small : (out A i x).card<11 :=
    lt_of_le_of_lt (card_le_card (erase_subset _ _)) low
  by_contra! fail
  have e : (∑ j∈(row A i)ᶜ,((out A i j).card-10)) < ∑ _∈(row A i)ᶜ,(1:ℕ) := by
    apply sum_lt_sum
    · intro j mj;have := fail _ mj;omega
    exact ⟨x,nx,by omega⟩
  rw [sum_const,smul_eq_mul,card_compl,Fintype.card_fin,show (row A i).card=11 from k] at e
  have z := splitMass A i (row A i)
  rw [m,k,occCost,wt,show (row A i).card=11 from k] at z
  unfold extra at z
  omega
#print axioms markedHigh
#print axioms needTall
end Bit11
