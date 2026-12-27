import Sum329
import FamilyLists
open Finset Z R2
namespace Sharp
open Fast (Data Move go blocks endList)
set_option maxHeartbeats 2000000

def Routes : Prop :=
  (∀ v ∈ F5.stars12, Move 5 6 11 v Fast.eleven) ∧
  (∀ v ∈ Fast.eleven, Move 4 17 17 v endList) ∧
  (∀ v ∈ F5.base12, Move 4 15 15 v Fast.fifteen) ∧
  (∀ v ∈ Fast.fifteen, Move 3 1 1 v endList)

theorem census (routes : Routes) {X I : Finset V} {B : V → Finset V}
    (h : Pack X I B) (hx : X.card=12) (hi : I.card=28) (w : weight I B=123) :
    F5.Listed 12 X (I.image B) endList := by
  obtain ⟨a,b,c,d⟩ := routes
  have sm := noSix123 h hx hi w.ge
  have p : freq I B 5 ≤ 12 :=
    (fiveBound (restrictPack h (filter_subset _ _)) hx.le (fun i m => (mem_filter.mp m).2)).trans hx.le
  have u := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 4+(if (B j).card=5 then 1 else 0)) (by
     intro j mj;have := sm j mj;split <;> omega)
  have v := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 3+(if (B j).card=4 then 1 else 0)+2*(if (B j).card=5 then 1 else 0))
    (by intro j mj;have := sm j mj;split_ifs <;> omega)
  have x := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 2+(if (B j).card=3 then 1 else 0)+2*(if (B j).card=4 then 1 else 0)+
      3*(if (B j).card=5 then 1 else 0)) (by intro j mj;have := sm j mj;split_ifs <;> omega)
  have y := sum_le_sum (s:=I) (g:=fun j => (B j).card)
    (f:=fun j => 4*(if (B j).card=4 then 1 else 0)+5*(if (B j).card=5 then 1 else 0))
    (by intro j mj;split_ifs <;> omega)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hi,← card_filter] at u v x y
  change weight I B ≤ 28*4+freq I B 5 at u
  change weight I B ≤ 28*3+freq I B 4+2*freq I B 5 at v
  change weight I B ≤ 28*2+freq I B 3+2*freq I B 4+3*freq I B 5 at x
  change 4*freq I B 4+5*freq I B 5 ≤ weight I B at y
  have t := hist h hx
  have f3 := frequency h (k:=3) (by decide)
  have f4 := frequency h (k:=4) (by decide)
  have f5 := frequency h (k:=5) (by decide)
  by_cases full : freq I B 5=12
  · have old := Fast.catalog12 t (by omega)
    have mid := go t old (by omega) c
    exact go t mid (by omega) d
  have old := Fast.star t (by omega)
  have mid := go t old (by omega) a
  exact go t mid (by omega) b

theorem closed123 (routes : Routes) (all : ∀ v ∈ endList, Quick.Avoid 12 7 v) : No123 := by
  intro A f mass i k w
  obtain ⟨v,mv,rep⟩ := census routes (packRow A f i) k (by simp) w
  have u := all v mv A f i k rep
  have t := splitMass A i (row A i)
  rw [mass,k,occCost,w,show (row A i).card=12 from k] at t
  omega

theorem answer (routes : Routes) (base : Quick.Avoid 11 3 F5.h0)
    (all : ∀ v ∈ endList, Quick.Avoid 12 7 v) : ¬ ZGoal 29 3 330 :=
  combine base (closed123 routes all)
#print axioms answer
end Sharp
