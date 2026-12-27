import Transfer27
import Out27
open Finset Z R2
namespace G27
open F5 (Bucket Bins Present pop)
open R4 (p Good charge receipt)
set_option maxHeartbeats 2100000
def Exposed (n w t : ℕ) (s : Bucket) : Prop :=
  ∀ A : Mat27, Free A → ∀ i, d A i=n → cost A i=w →
    Present n ((row A i).image up) (project A i (row A i) up) s →
      Good A i ∨ extra A i (row A i)≤t

def score (n w : ℕ) (D : Bucket) :=
  let amount := (D.map (fun z => p (pop z 26 + 1))).sum
  decide D.Nodup && D.all (fun z => decide (z < 2^26)) &&
    decide (1000*(15*n+w)+n*p n+667 ≤ 1000*(n*(n-1)+164)+amount)
variable {n w t : ℕ} {s D : Bucket}

theorem direct (v : Avoid n t s) : Exposed n w t s :=
  fun A f i k _ rep => Or.inr (v A f i k up inj.injOn rep)

theorem paidFor (ad : HOK n s D []) (a : score n w D) : Exposed n w t s := by
  intro A _ i k z rep
  left
  simp only [score,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨nodup,sz⟩,ok⟩ := a
  obtain ⟨e,he,_,inc,_⟩ := projectRows inj.injOn ad rep
  choose! j inS eq using inc
  have distinct : Set.InjOn j ↑D.toFinset := by
    intro x mx y my same
    have xm := List.mem_toFinset.mp mx
    have ym := List.mem_toFinset.mp my
    have h : (mask x).image e=(mask y).image e := by rw [eq x xm,eq y ym,same]
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases lt : b<26
    · have m : x.testBit b = true ↔ y.testBit b = true := by
        have l : ∀ z, z ∈ D → (z.testBit b=true ↔ e b ∈ (mask z).image e) := by
          intro q _
          constructor
          · intro v;exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr lt,v⟩)
          intro v
          obtain ⟨c,mc,ce⟩ := mem_image.mp v
          obtain ⟨b0,u⟩ := mem_filter.mp mc
          have bc := he b0 (mem_range.mpr lt) ce
          exact bc ▸ u
        rw [l _ xm,l _ ym,h]
      exact Bool.eq_iff_iff.mpr m
    have u : 2^26 ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((sz _ xm).trans_le u),Nat.testBit_lt_two_pow ((sz _ ym).trans_le u)]
  have g (x) (mx : x ∈ D.toFinset) : p (d (tr A) (j x))=p (pop x 26+1) := by
    have m := List.mem_toFinset.mp mx
    have inc : i ∈ row (tr A) (j x) := by simpa [row,tr] using inS x m
    have c : (mask x).card=((mask x).image e).card :=
      (card_image_of_injOn (he.mono (show mask x ⊆ range 26 from filter_subset _ _))).symm
    rw [popMask,c,eq x m,out,card_erase_add_one inc]
    rfl
  have sj : D.toFinset.image j ⊆ row A i :=
    image_subset_iff.mpr (fun _ m => inS _ (List.mem_toFinset.mp m))
  have u := sum_le_sum_of_subset (f:=fun x => p (d (tr A) x)) sj
  rw [sum_image distinct,sum_congr rfl g,List.sum_toFinset _ nodup] at u
  unfold Good charge
  rw [k,z]
  unfold receipt
  exact ok.trans (Nat.add_le_add_left u _)
#print axioms paidFor
end G27
