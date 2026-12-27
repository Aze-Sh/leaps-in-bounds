import Enum310
open Finset Z R2
namespace D310
set_option maxHeartbeats 650000
set_option maxRecDepth 16000
variable {A : M} {i j : P}


/-- Interface for the nine-block argument, with the high line on the left. -/
def OnTen (A : M) := ∀ i j,j∈row A i → 13≤d A i →
    d (tr A) j=10 → cost (tr A) j=107 → d A i=13 ∧ cost A i≤123

def gapAt (A : M) (i : P) := cap (d A i)-cost A i

variable {a b : Hist}
theorem realSlack (h : Limits A) (m : total A=311)
    (ma : Matches A a) (mb : Matches (tr A) b) :
    (∑ i,gapAt A i)=a.slack b := by
  have step (i : P) : gapAt A i + cost A i + q (d A i) =
      10*d A i+sm (d A i)+2*mid (d A i) := by
    rw [gapAt,Nat.sub_add_cancel (h i)]
    exact (capId (dBound A i)).1
  have z := sum_congr (s₁:=univ) rfl (fun i _ => step i)
  simp only [sum_add_distrib,←mul_sum] at z
  rw [show (∑ i,d A i)=311 from m,massId m] at z
  change (∑ i,gapAt A i)+(3143+C (tr A) phi)+C A q =
    10*311+C A sm+2*C A mid at z
  rw [ma,ma,ma,mb] at z
  unfold Hist.slack Hist.T Hist.S Hist.Q
  omega

theorem lowUnit (ma : Matches A a) (e : Ending a b) (i : P) : l (d A i)=lo (d A i) := by
  have p (j : P) (_ : j∈(univ:Finset P)) : lo (d A j)≤l (d A j) := by
    unfold lo l;split <;> omega
  have q : C A lo=C A l := (ma _).trans (e.1.symm.trans (ma _).symm)
  exact ((sum_eq_sum_iff_of_le p).mp q i (mem_univ _)).symm

theorem minTen (ma : Matches A a) (e : Ending a b) (i : P) : 10≤d A i := by
  have y := lowUnit ma e i
  unfold l lo at y
  split at y <;> omega

theorem largeLine (ma : Matches A a) (e : Ending a b) : ∃ i,13≤d A i := by
  by_contra! no
  have u : C A w ≤ C A hi := sum_le_sum (fun i _ => by
    have := no i;unfold w hi;split <;> omega)
  rw [ma,ma] at u
  exact (not_le_of_gt e.2.1) u

theorem minFour (h : Limits A) (ht : Limits (tr A)) (m : total A=311)
    (ma : Matches A a) (mb : Matches (tr A) b)
    (x : Ending a b) (y : Ending b a) (n : OnTen A) : 4≤b.slack a := by
  obtain ⟨i,g⟩ := largeLine ma x
  have r : 4≤q (d A i) := by
    have v := dBound A i
    generalize d A i=k at g v ⊢
    interval_cases k <;> decide
  have target := r.trans (qCap h i)
  have lt (j : P) (mj : j∈row A i) : l (d (tr A) j) ≤ gapAt (tr A) j := by
    have low := minTen mb y j
    by_cases k : d (tr A) j=10
    · have u := ht j
      rw [k,show cap 10=107 by decide] at u
      by_cases paid : cost (tr A) j=107
      · obtain ⟨degree,expense⟩ := n i j mj g k paid
        have d := amt A i
        have l0 := negCap A i
        rw [degree] at d
        rw [mb] at l0
        have b7 : 7≤b.a := by unfold Hist.a;omega
        have z := single_le_sum (f:=gapAt A) (fun _ _ => Nat.zero_le _) (mem_univ i)
        rw [realSlack h m ma mb,gapAt,degree,show cap 13=126 by decide] at z
        have := y.2.2.1
        omega
      rw [gapAt,k,show cap 10=107 by decide]
      unfold l;omega
    unfold l;omega
  have t := (sum_le_sum lt).trans (sum_le_sum_of_subset (subset_univ _))
  rw [realSlack (A:=tr A) ht ((trTotal A).trans m) mb ma] at t
  exact le_trans target t

theorem finalWeights (f : Free A) (m : total A=311) (x : Basic A) (y : Basic (tr A))
    (p : OnTen A) (r : OnTen (tr A)) (cert : Checked) :
    readHist A=lastHist ∧ readHist (tr A)=lastHist ∧ Limits A ∧ Limits (tr A) ∧
    Matches A lastHist ∧ Matches (tr A) lastHist := by
  obtain ⟨ex,h,k,u,v⟩ := numerical cert A f m x y
  have t := (trTotal A).trans m
  have ey : Ending (readHist (tr A)) (readHist A) := (numerical cert _ (trFree f) t y x).1
  have ma := getHist m u
  have mb := getHist t v
  have s := minFour h k m ma mb ex ey p
  have d := minFour (A:=tr A) k h t mb ma ey ex r
  have ea := ex.2.2.2 d s
  have eb := ey.2.2.2 s d
  exact ⟨ea,eb,h,k,ea ▸ ma,eb ▸ mb⟩
#print axioms finalWeights
end D310