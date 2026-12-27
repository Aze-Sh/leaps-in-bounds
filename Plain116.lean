import Upper28
import Routes28
open Finset
open Z (Pack weight load)
open F5 (V Family Bucket Bins Present Listed)
open Fast (blocks)
open Pass28 (go stop)
namespace Shape29
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000
variable {X I : Finset V} {B : V → Finset V}


def Case (F : Family) (p q t : ℕ) : Prop :=
  blocks F 5=p ∧ blocks F 4=q ∧ blocks F 3=t

def Ordinary (I : Finset V) (B : V → Finset V) : Prop :=
  (∀ i∈I,3≤(B i).card ∧ (B i).card≤5) ∧ Set.InjOn B ↑I ∧
    (Case (I.image B) 4 24 0 ∨ Case (I.image B) 5 22 1 ∨ Case (I.image B) 6 20 2)

def special : Bucket := [111,177,212,312,338,387,420,456,562,600,646,680,
  705,778,789,864,1076,1105,1157,1178,1248,1289,1314,1348,1548,1569,1602,1920]

/-- The 11-point prohibitions from the 27-block catalog are statements
    about the numbers of four- and five-sets and apply at width 28. -/
theorem smallCounts (h : Pack X I B) (hx : X.card=11)
    (u : 32 ≤ blocks (I.image B) 4 + 2*blocks (I.image B) 5) :
    blocks (I.image B) 5≤6 ∧
       (blocks (I.image B) 5=6 → blocks (I.image B) 4≤20) := by
  have d := G28.prep h hx
  have c := Pass28.allCases
  have l : blocks (I.image B) 5 ≤ 11 := by
    rw [Sharp.frequency h (by decide)]
    exact (Z.fiveBound (Z.restrictPack h (filter_subset _ _)) (by omega)
      (fun _ m => (mem_filter.mp m).2)).trans hx.le
  by_cases p6 : 6≤blocks (I.image B) 5
  case neg => omega
  obtain ⟨sy,inc,ep,_⟩ := F5.extracted h hx
  have pb : 5 ≤ (F5.binsOf I B 5).card := by
    rw [Sharp.frequency h (by decide)] at p6
    rw [ep]
    exact (show 5≤Sharp.freq I B 5 by omega)
  have a := F5.classify11 ⟨sy.p,pb,by simp⟩
  have old := F5.listedMono a (Subset.trans subset_union_left inc)
  have l6 := go d old p6 c.jobNext5
  by_cases p7 : 7 ≤ blocks (I.image B) 5
  case neg =>
    have q := go d l6 (by omega) c.jobSix
    by_cases need : 21 ≤ blocks (I.image B) 4
    · exact False.elim (stop (go d q need c.jobNoOne))
    omega
  exfalso
  have l7 := go d l6 p7 c.jobNext6
  by_cases p8 : 8 ≤ blocks (I.image B) 5
  case neg => exact stop (go d l7 (by omega) c.jobBan7)
  have l8 := go d l7 p8 c.jobNext7
  by_cases p9 : 9 ≤ blocks (I.image B) 5
  case neg => exact stop (go d l8 (by omega) c.jobBan8)
  have l9 := go d l8 p9 c.jobNext8
  by_cases p10 : 10 ≤ blocks (I.image B) 5
  case neg => exact stop (go d l9 (by omega) c.jobBan9)
  have l10 := go d l9 p10 c.jobNext9
  by_cases p11 : 11 ≤ blocks (I.image B) 5
  case neg => exact stop (go d l10 (by omega) c.jobBan10)
  have l11 := go d l10 p11 c.jobNext10
  exact stop (go d l11 (by omega) c.jobBan11)

theorem plain (h : Pack X I B) (hx : X.card=11) (hi : I.card=28)
    (w : weight I B=116) (sm : ∀ i∈I,(B i).card≤5) :
    Ordinary I B := by
  have u := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 4+(if (B j).card=5 then 1 else 0)) (by
     intro j mj;have := sm j mj;split <;> omega)
  have v := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 3+(if (B j).card=4 then 1 else 0)+2*(if (B j).card=5 then 1 else 0))
    (by intro j mj;have := sm j mj;split_ifs <;> omega)
  have t := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 2+(if (B j).card=3 then 1 else 0)+2*(if (B j).card=4 then 1 else 0)+
      3*(if (B j).card=5 then 1 else 0)) (by
      intro j mj;have := sm j mj;split_ifs <;> omega)
  have r := sum_le_sum (s:=I) (g:=fun j => (B j).card)
    (f:=fun j => 3*(if (B j).card=3 then 1 else 0)+4*(if (B j).card=4 then 1 else 0)+
      5*(if (B j).card=5 then 1 else 0)) (by
      intro j mj;split_ifs <;> omega)
  let g (j : V) := (if (B j).card=3 then 1 else 0)+(if (B j).card=4 then 1 else 0)+
                    (if (B j).card=5 then 1 else 0)
  have one (j) (_ : j∈I) : g j≤1 := by unfold g;split_ifs <;> omega
  have cap := sum_le_sum one
  unfold g at cap
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hi,← card_filter] at u v t r cap
  unfold weight at w
  have cc (k : ℕ) (hk : 3≤k) : (I.filter fun i => (B i).card=k).card=blocks (I.image B) k :=
    (Sharp.frequency h hk).symm
  simp only [cc 3 (by decide),cc 4 (by decide),cc 5 (by decide)] at u v t r cap
  have b : 32 ≤ blocks (I.image B) 4 + 2*blocks (I.image B) 5 := by omega
  have q := smallCounts h hx b
  have eq : (∑ j∈I,g j)=∑ _∈I,(1:ℕ) := by
    unfold g
    simp only [sum_add_distrib,sum_const,smul_eq_mul,hi,← card_filter,cc 3 (by decide),cc 4 (by decide),cc 5 (by decide)]
    omega
  have large (i) (mi : i∈I) : 3≤(B i).card := by
    have e := (sum_eq_sum_iff_of_le one).mp eq i mi
    unfold g at e
    split_ifs at e <;> omega
  refine ⟨fun i mi => ⟨large i mi,sm i mi⟩,?_,?_⟩
  · intro i mi j mj e
    by_contra ne
    have low := large i mi
    have z := h.meet i mi j mj ne
    rw [← e,inter_self] at z
    omega
  unfold Case
  have low : 4≤blocks (I.image B) 5 := by omega
  generalize blocks (I.image B) 5=p at low q u v t r cap ⊢
  have high := q.1
  interval_cases p <;> omega

#print axioms smallCounts
#print axioms plain
end Shape29
