import KnownRows28
open Finset
open F5 (Bucket Bins conflicts has3)
open Quick (pack unit base b)
namespace Mark28
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {n m r p k j : ℕ} {D : Bucket}

def Spot (n p m x : ℕ) := ∃ i<n, I11.pix p i=x ∧ m.testBit (29*i)=false
def separate (D : Bucket) (J : Finset Even.V) (g : Even.V→ℕ) :=
  ∀ u∈J,∀ v∈J,u≠v → conflicts D (g u) (g v)=false
def pay (k : ℕ) (J : Finset Even.V) (g : Even.V→ℕ) := ∑ u∈J,(F5.pop (g u) 28-k)
variable {J : Finset Even.V} {g : Even.V → ℕ} {T : Bucket} {cap : ℕ}

theorem stablePop (v) : stable v=F5.pop v 28 := by
  cases v with
  | zero => decide
  | succ v => exact samePop _ _

theorem flagsMember (T : Bucket) (i : ℕ)
    (u : (I11.flags T).testBit (29*i)) : i∈T := by
  induction T with
  | nil => simp [I11.flags] at u
  | cons j T ih =>
    change ((1 <<< (29*j)) ||| I11.flags T).testBit (29*i)=true at u
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at u
    rcases u with v|m
    · exact List.mem_cons.mpr (Or.inl (by omega))
    exact List.mem_cons_of_mem _ (ih m)

theorem oneClass (d : Even.Small D) (ok : validClass D p k cap T)
    (a : separate D J g) (part : ∀ i∈J, g i ∈ T.map (I11.pix p)) : pay k J g ≤ cap := by
  simp only [validClass,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    stablePop,Bit11.sameHit] at ok
  have sm : ∀ x∈T.map (I11.pix p), x<b := by
    intro x mx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mx
    exact pixSmall _ _
  have c : J.card≤1 := by
    apply card_le_one.mpr
    intro i mi j mj
    by_contra ne
    have y := Quick.gridSound sm sm d ok.2 _ (part _ mi) _ (part _ mj)
    rw [a i mi j mj ne] at y
    contradiction
  have r := sum_le_card_nsmul J (fun x => F5.pop (g x) 28-k) cap (by
    intro i mi
    have := ok.1 _ (part i mi)
    omega)
  rw [smul_eq_mul] at r
  exact r.trans ((Nat.mul_le_mul_right _ c).trans_eq (one_mul _))

theorem priceOK {count code}
    (d : Even.Small D) (ok : certify D p n k count cap m code)
    (a : separate D J g) (spots : ∀ i∈J, Spot n p m (g i)) : pay k J g ≤ cap := by
  induction count generalizing J m code cap with
  | zero =>
    have eq : I11.unit n &&& m = I11.unit n := beq_iff_eq.mp ok
    have empty : J=∅ := by
      apply eq_empty_of_forall_notMem
      intro i mi
      obtain ⟨j,bj,_,t⟩ := spots _ mi
      have v := congrArg (fun z : ℕ => z.testBit (29*j)) eq
      simp [Nat.testBit_and,unitSlot bj,t] at v
    simp [empty,pay]
  | succ count ih =>
    rw [certify] at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    let H := digits (code >>> 14) ((code >>> 5) &&& 511)
    let K := J.filter (fun i=> g i ∈ H.map (I11.pix p))
    have sub : K⊆J := filter_subset _ _
    have y : pay k K g ≤ (code &&& 31) :=
      oneClass d ok.1.2 (fun i mi j mj => a i (sub mi) j (sub mj))
        (fun i mi => (mem_filter.mp mi).2)
    have t : pay k (J \ K) g ≤ cap-(code &&& 31) := by
      apply ih ok.2 (fun i mi j mj => a i (mem_sdiff.mp mi).1 j (mem_sdiff.mp mj).1)
      intro i mi
      obtain ⟨mu,nu⟩ := mem_sdiff.mp mi
      obtain ⟨j,bj,e,off⟩ := spots _ mu
      have hide : (I11.flags H).testBit (29*j)=false := by
        apply Bool.eq_false_iff.mpr
        intro bad
        exact nu (mem_filter.mpr ⟨mu,List.mem_map.mpr ⟨j,flagsMember H j bad,e⟩⟩)
      refine ⟨j,bj,e,?_⟩
      change (m ||| I11.flags H).testBit (29*j)=false
      rw [Nat.testBit_or,off,hide];rfl
    have z : pay k (J \ K) g + pay k K g=pay k J g := sum_sdiff sub
    have := ok.1.1
    omega

theorem limit {code} (d : Even.Small D) (ok : closed D p n k cap m code)
    (a : separate D J g) (spots : ∀ i∈J, Spot n p m (g i)) :
    pay k J g < cap := by
  simp only [closed,Bool.and_eq_true,decide_eq_true_eq] at ok
  have := priceOK d ok.2 a spots
  omega

#print axioms limit
end Mark28
