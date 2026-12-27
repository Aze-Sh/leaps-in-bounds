import OuterGain28
open Finset
open F5 (Bucket Bins conflicts has3)
open Quick (pack unit base b)
namespace Mark28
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
    (t : ready p n m d w) : G28.Avoid 12 19 p.rows := by
  classical
  let Y := (List.range (2^27)).filter (fun x => decide (11≤(G28.mask x).card ∧ Eligible p.D x))
  have pool : G28.Exhausts (names p.D) Y := by
    intro x sm rank ok
    exact List.mem_filter.mpr ⟨List.mem_range.mpr sm,decide_eq_true ⟨rank,ok⟩⟩
  refine G28.exclude (matchH cover) pool ?_
  intro J g width firm
  have a (i) (mi : i∈J) : g i<2^27 ∧ 11≤(G28.mask (g i)).card ∧ Eligible p.D (g i) := by
    obtain ⟨v,e⟩ := List.mem_filter.mp (show g i ∈ Y from (firm.1.1 i mi).1)
    exact ⟨List.mem_range.mp v,of_decide_eq_true e⟩
  have nz (i) (mi : i∈J) : 0<g i := by
    have b := (a i mi).2.1
    by_contra! z
    have q : g i=0 := by omega
    simp [q,G28.mask] at b
  by_contra! large
  have low : 20≤pay 10 J g := large
  have high : 4≤pay 11 J g := by
    have b := sum_le_sum (s:=J) (f:=fun i=>F5.pop (g i) 28-10)
      (g:=fun i=>F5.pop (g i) 28-11+1) (fun i _=>by omega)
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at b
    change pay 10 J g≤pay 11 J g+J.card at b
    omega
  simp only [ready,Bool.and_eq_true] at t
  apply verified t.1.1 t.1.2 t.2 (columnsSmall p.D) firm.1.2.1 firm.1.2.2 _ _ high low
  · intro i mi peak
    obtain ⟨b,_,q⟩ := a i mi
    rw [F5.popMask,G28.masksEq b] at peak
    exact activated t.1.1 (nz i mi) (full cover _ b peak q)
  intro useLarge i mi
  obtain ⟨b,level,q⟩ := a i mi
  exact activated t.1.2 (nz i mi) (allHeavy cover useLarge _ b level q)
#print axioms excludeAll
end Mark28
