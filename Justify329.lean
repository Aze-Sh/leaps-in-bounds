import CheckOuter329
import SC329
open Finset
open F5 (Bucket Bins conflicts has3)
open Quick (pack unit base b)
namespace M329
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {n m r p k j : ℕ} {D : Bucket}


theorem justified {P : Instance} {n m : ℕ} {s : Query}
    (u : witness n P.high) (v : witness m P.both)
    (ok : Closed P n m s) {J : Finset Span.V} {g : Span.V → ℕ}
    (small : Even.Small s.used) (adj : separate s.used J g) (trip : Third J g)
    (hi : ∀ i∈J,12≤F5.pop (g i) 28 → Spot n P.high s.upper (g i))
    (both : P.extra=true → ∀i∈J,Spot m P.both s.lower (g i))
    (goal : s.target≤pay 11 J g) (target : s.total≤pay 10 J g) : False := by
  induction ok generalizing J with
  | checked d w chk =>
    exact verified u v chk small adj trip hi both goal target
  | @split s j _ _ left right =>
    let e := s.target
    let r := s.total
    let z := I11.pix P.high j
    by_cases present : ∃ i∈J,g i=z
    · obtain ⟨i,mi,mz⟩ := present
      have sz : z<b := pixSmall _ _
      apply left (J:=J.erase i) _ _ _ _ _ _ _
      · intro i' mm
        rcases List.mem_cons.mp mm with rfl|q
        · exact sz
        exact small _ q
      · have h := improves adj trip mi
        rw [mz] at h
        exact h
      · exact fun s ms t mt l ml => trip s (mem_erase.mp ms).2 t (mem_erase.mp mt).2 l (mem_erase.mp ml).2
      · intro r mr big
        obtain ⟨a,h⟩ := mem_erase.mp mr
        have y := adj i mi r h a.symm
        rw [mz] at y
        exact spotKept (hi r h big) u small sz y
      · intro fl r mr
        obtain ⟨a,h⟩ := mem_erase.mp mr
        have y := adj i mi r h a.symm
        rw [mz] at y
        exact spotKept (both fl r h) v small sz y
      · have e0 := paidAfter (g:=g) mi 11
        rw [mz] at e0
        change e-(stable z-11)≤pay 11 (J.erase i) g
        omega
      · have e0 := paidAfter (g:=g) mi 10
        rw [mz] at e0
        change r-(stable z-10)≤pay 10 (J.erase i) g
        omega
    apply right small adj trip _ both goal target
    intro i mi big
    exact spotOmit (hi i mi big) (fun q => present ⟨i,mi,q⟩)

theorem excludeClosed {p : Instance} (cover : complete p)
    (t : Finished p n m) : Span.Limit29 11 2 p.rows := by
  classical
  refine Span.useOutside (matchH cover) ?_
  intro J g width firm
  by_contra! large
  have low : 22≤pay 10 J g := large
  have high : 4≤pay 11 J g := by
    have b0 := sum_le_sum (s:=J) (f:=fun i=>F5.pop (g i) 28-10)
      (g:=fun i=>F5.pop (g i) 28-11+1) (fun _ _ => by omega)
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at b0
    change pay 10 J g≤pay 11 J g+J.card at b0
    omega
  let K := J.filter (fun i=>11≤F5.pop (g i) 28)
  have cut (t) (y : 10≤t) : pay t K g=pay t J g := by
    unfold pay K
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split <;> omega
  rw [←cut 10 (by decide)] at low
  rw [←cut 11 (by decide)] at high
  have useK : Span.Admissible (names p.D) K g :=
    ⟨Span.restrict firm.1 (show K⊆J from filter_subset _ _),fun i mi => firm.2 i (mem_filter.mp mi).1⟩
  have nz (i) (mi : i∈K) : 0<g i := by
    have b := (mem_filter.mp mi).2
    by_contra! z
    rw [show g i=0 by omega,show F5.pop 0 28=0 by decide] at b
    omega
  have sem : separate (names p.D) K g := by
    intro i mi j mj ne
    apply Bool.eq_false_iff.mpr
    intro flag
    obtain ⟨z,hz,bad⟩ := List.any_eq_true.mp flag
    have u : (g i &&& g j &&& z) < 2^28 :=
      Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt (useK.1.1 i mi))
    exact (Nat.not_succ_le_self 2) ((F5.large u bad).trans (useK.1.2.1 i mi j mj ne z hz))
  have triple : Third K g := by
    intro i mi j mj k mk ij ik jk
    apply Bool.eq_false_iff.mpr
    intro bad
    have u : (g i &&& g j &&& g k) < 2^28 :=
      Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt (useK.1.1 i mi))
    exact (Nat.not_succ_le_self 2) ((F5.large u bad).trans (useK.1.2.2 i mi j mj k mk ij ik jk))
  obtain ⟨u,v,both⟩ := t
  apply justified u v both (columnsSmall p.D) sem triple _ _ high low
  · intro i mi peak
    rw [F5.popMask] at peak
    exact activated u (nz i mi) (full cover _ (useK.1.1 i mi) peak (useK.2 i mi))
  intro useLarge i mi
  have level := (mem_filter.mp mi).2
  rw [F5.popMask] at level
  exact activated v (nz i mi) (allHeavy cover useLarge _ (useK.1.1 i mi) level (useK.2 i mi))
#print axioms excludeClosed
end M329
