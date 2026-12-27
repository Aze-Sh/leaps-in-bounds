import Last310
open Finset Z R2
namespace D310
set_option maxHeartbeats 500000
set_option maxRecDepth 16000
variable {A : M} {i j : P}


def lastPrice (k : ℕ) := if k=13 then 8 else if k=12 then 2 else 0

theorem lastMax (m : Matches A lastHist) (i : P) : d A i≤13 := by
  let bad (k : ℕ) := k-13
  have z : C A bad=0 := (m _).trans (by decide)
  have t : bad (d A i) ≤ C A bad := single_le_sum (f:=fun j=>bad (d A j))
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold bad at t z
  omega

theorem lastLow (h : Limits A) (m : total A=311)
    (ma : Matches A lastHist) (mb : Matches (tr A) lastHist) : 24≤lowSum A := by
  have t (i : P) : 7*lo (d A i)≤lo (d A i)*Zed A i+gapAt A i := by
    by_cases p : d A i<11
    · have min : 10≤d A i :=
        minTen (b:=lastHist) ma (by decide) i
      have k : d A i=10 := by omega
      have v := amt A i
      rw [k] at v
      rw [gapAt,k,show cap 10=107 by decide,show lo 10=1 by decide]
      omega
    simp [lo,p]
  have r := sum_le_sum (s:=univ) (fun i _ => t i)
  rw [←mul_sum,sum_add_distrib,realSlack h m ma mb] at r
  change 7*C A lo≤lowSum A+lastHist.slack lastHist at r
  rw [ma,show lastHist.ev lo=4 by decide,show lastHist.slack lastHist=4 by decide] at r
  omega

theorem coversAux (g : P→ℕ) (Y : Finset P) (sum : (∑ i,g i)=4)
    (full : 4≤∑ i∈Y,g i) (i : P) (p : 0<g i) : i∈Y := by
  by_contra no
  have sub : Y⊆univ.erase i := by
    intro u mu
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro v;exact no (v ▸ mu)
  have y : 4≤∑ i∈univ.erase i,g i := full.trans (sum_le_sum_of_subset sub)
  rw [←add_sum_erase _ _ (mem_univ i)] at sum
  omega

theorem coversLow (ht : Limits (tr A)) (ma : Matches A lastHist)
    (j : P) (d13 : d (tr A) j=13) (i : P) (mi : d A i<11) : i∈row (tr A) j := by
  have c : C A l=4 := (ma _).trans (by decide)
  have r := qCap ht j
  rw [d13,show q 13=4 by decide] at r
  refine coversAux (fun u=>l (d A u)) (row (tr A) j) c r i ?_
  unfold l;omega

theorem lastHigh (f : Free A) (ht : Limits (tr A))
    (ma : Matches A lastHist) (mb : Matches (tr A) lastHist)
    (cb : readHist (tr A)=lastHist) : lowSum A≤22 := by
  let X := univ.filter (fun j=>d (tr A) j=13)
  have x2 : X.card=2 := congrArg Hist.n13 cb
  obtain ⟨j,mj⟩ := card_pos.mp (show 0<X.card by omega)
  have sj : d (tr A) j=13 := (mem_filter.mp mj).2
  have p : (X.erase j).card=1 := by rw [card_erase_of_mem mj,x2]
  obtain ⟨k,mk⟩ := card_pos.mp (show 0<(X.erase j).card by omega)
  obtain ⟨kj,ck⟩ := mem_erase.mp mk
  have sk : d (tr A) k=13 := (mem_filter.mp ck).2
  have price (c : P) : w (d (tr A) c)*(∑ i∈row (tr A) c, lo (d A i)) ≤
      lastPrice (d (tr A) c) := by
    have le := lastMax mb c
    by_cases d12 : d (tr A) c=12
    · have u : (row (tr A) c).filter (fun i=>d A i<11) ⊆
          row (tr A) j ∩ row (tr A) k ∩ row (tr A) c := by
        intro i mi
        obtain ⟨r,b⟩ := mem_filter.mp mi
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨coversLow ht ma _ sj i b,coversLow ht ma _ sk i b⟩,r⟩
      have h := (card_le_card u).trans (tripleInter (trFree f) j k c kj.symm
        (by rintro rfl;omega) (by rintro rfl;omega))
      rw [d12,show w 12=1 by decide,one_mul,show lastPrice 12=2 by decide]
      unfold lo
      rw [←card_filter]
      exact h
    by_cases d13 : d (tr A) c=13
    · rw [d13,show w 13=2 by decide,show lastPrice 13=8 by decide]
      have q : (∑ i∈row (tr A) c, lo (d A i)) ≤ C A lo := sum_le_sum_of_subset (subset_univ _)
      rw [ma,show lastHist.ev lo=4 by decide] at q
      omega
    rw [show w (d (tr A) c)=0 by unfold w;omega,zero_mul]
    omega
  have u := sum_le_sum (s:=univ) (fun c _ => price c)
  have v := across A (fun i=>lo (d A i)) (fun j=>w (d (tr A) j))
  exact v.trans_le (u.trans_eq ((mb lastPrice).trans (by decide)))

theorem impossible (cert : Checked) (f : Free A) (m : total A=311)
    (x : Basic A) (y : Basic (tr A)) (p : OnTen A) (r : OnTen (tr A)) : False := by
  obtain ⟨_,cb,h,ht,ma,mb⟩ := finalWeights f m x y p r cert
  have lo0 := lastLow h m ma mb
  have hi0 := lastHigh f ht ma mb cb
  omega
#print axioms impossible
end D310
