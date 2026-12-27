import Prune329
import Transport329
open Finset
open F5 (Bucket Bins conflicts has3)
open Quick (pack unit base b)
namespace M329
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {n m r p k j : ℕ} {D : Bucket}

theorem columnsSmall (D : ℕ) : Even.Small (names D) := by
  intro x mx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mx
  exact Nat.and_le_right.trans_lt (by decide)

theorem activated {p x v : ℕ} (ok : witness n p) (nz : 0<x)
    (a : ∃ j<2^v,pos p j=x) : Spot n p 0 x := by
  obtain ⟨i,_,e⟩ := a
  exact ⟨i,entryBound ok nz e,e,by simp⟩

theorem excludeAll {p : Instance} {d w : ℕ} (cover : complete p)
    (t : ready p n m d w) : Span.Limit29 11 2 p.rows := by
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
  simp only [ready,Bool.and_eq_true] at t
  apply verified t.1.1 t.1.2 t.2 (columnsSmall p.D) sem triple _ _ high low
  · intro i mi peak
    rw [F5.popMask] at peak
    exact activated t.1.1 (nz i mi) (full cover _ (useK.1.1 i mi) peak (useK.2 i mi))
  intro useLarge i mi
  have level := (mem_filter.mp mi).2
  rw [F5.popMask] at level
  exact activated t.1.2 (nz i mi) (allHeavy cover useLarge _ (useK.1.1 i mi) level (useK.2 i mi))
#print axioms excludeAll
end M329
