import Hist310
open Finset Z R2
namespace D310
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
variable {A : M} {i j : P}


def buildHist (e f g h k i : ℕ) : Hist :=
  let n10 := k+2*h+3*g+4*f+5*e-3-2*i
  ⟨i,n10,28-(i+n10+k+h+g+f+e),k,h,g,f,e⟩

def rawHist : List Hist :=
  (List.range 2).flatMap fun e =>
    (List.range 3).flatMap fun f =>
      (List.range 5).flatMap fun g =>
        (List.range 9).flatMap fun h =>
          let x := 17-(14*e+8*f+4*g+2*h)
          (List.range (x+1)).flatMap fun k =>
            (List.range ((x-k)/4+1)).map fun i => buildHist e f g h k i

def catalog : List Hist := rawHist.filter fun a => decide (Eligible a)

theorem feeValues (a : Hist) :
    a.ev fee=4*a.n9+a.n12+2*a.n13+4*a.n14+8*a.n15+14*a.n16 := by
  rw [Hist.ev,show fee 9=4 by decide,show fee 10=0 by decide,
    show fee 11=0 by decide,show fee 12=1 by decide,show fee 13=2 by decide,
    show fee 14=4 by decide,show fee 15=8 by decide,show fee 16=14 by decide]
  ring

theorem valid {a : Hist} (v : Eligible a) : a∈catalog := by
  rw [catalog,List.mem_filter]
  refine ⟨?_,decide_eq_true v⟩
  obtain ⟨n,p,_,u⟩ := v
  rw [feeValues] at u
  simp only [Hist.n,Hist.p,Hist.a,Hist.ev,l,w] at n p
  unfold rawHist
  refine List.mem_flatMap.mpr ⟨a.n16,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨a.n15,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨a.n14,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨a.n13,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  refine List.mem_flatMap.mpr ⟨a.n12,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_map.mpr ⟨a.n9,List.mem_range.mpr (by omega),?_⟩
  have t : a.n12+2*a.n13+3*a.n14+4*a.n15+5*a.n16-3-2*a.n9=a.n10 := by omega
  have z : 28-(a.n9+a.n10+a.n12+a.n13+a.n14+a.n15+a.n16)=a.n11 := by omega
  simp only [buildHist,t,z]

def lastHist : Hist := ⟨0,4,19,3,2,0,0,0⟩
def Ending (a b : Hist) : Prop :=
  a.a=a.alpha ∧ a.gamma<a.p ∧ (a.a<7 ∨ b.slack a<3) ∧
    (4≤a.slack b → 4≤b.slack a → a=lastHist)
instance (a b : Hist) : Decidable (Ending a b) := by unfold Ending;infer_instance

def witness (a b : Hist) : Bool := decide (Fits a b → Fits b a → Ending a b)
def Checked : Prop := ∀ a ∈ catalog,∀ b ∈ catalog,witness a b=true
theorem numerical (checked : Checked) (A : M) (f : Free A) (m : total A=311)
    (x : Basic A) (y : Basic (tr A)) :
    Ending (readHist A) (readHist (tr A)) ∧
      Limits A ∧ Limits (tr A) ∧ C A fee≤17 ∧ C (tr A) fee≤17 := by
  have t : total (tr A)=311 := (trTotal A).trans m
  have a := deficit y t
  change 2≤C A l at a
  have b := deficit x m
  have a0 := feeLow m a
  have b0 := feeLow t b
  have g := jointFee x y f m
  have ua : C A fee≤17 := by omega
  have ub : C (tr A) fee≤17 := by omega
  have xa := basicToLimits x t ub
  have yb : Limits (tr A) := basicToLimits y m ua
  have ma := getHist m ua
  have mb := getHist t ub
  have ca := valid (eligibility ma m a ua)
  have cb := valid (eligibility mb t b ub)
  have q := of_decide_eq_true (checked _ ca _ cb)
  exact ⟨q (fitOne f xa yb m ma mb) (fitOne (trFree f) yb xa t mb ma),xa,yb,ua,ub⟩

#print axioms numerical

end D310

