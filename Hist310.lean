import Budget310
import Three310
open Finset Z R2
namespace D310
set_option maxHeartbeats 500000
set_option maxRecDepth 16000
variable {A : M} {i j : P}

structure Hist where
  n9 : ℕ
  n10 : ℕ
  n11 : ℕ
  n12 : ℕ
  n13 : ℕ
  n14 : ℕ
  n15 : ℕ
  n16 : ℕ
  deriving DecidableEq, Repr

def Hist.ev (a : Hist) (g : ℕ → ℕ) :=
  a.n9*g 9+a.n10*g 10+a.n11*g 11+a.n12*g 12+a.n13*g 13+a.n14*g 14+a.n15*g 15+a.n16*g 16

def readHist (A : M) : Hist :=
  ⟨(univ.filter (fun j => d A j=9)).card,
    (univ.filter (fun j => d A j=10)).card,
    (univ.filter (fun j => d A j=11)).card,
    (univ.filter (fun j => d A j=12)).card,
    (univ.filter (fun j => d A j=13)).card,
    (univ.filter (fun j => d A j=14)).card,
    (univ.filter (fun j => d A j=15)).card,
    (univ.filter (fun j => d A j=16)).card⟩

def Matches (A : M) (a : Hist) : Prop := ∀ g, C A g=a.ev g

theorem getHist (m : total A=311) (u : C A fee≤17) : Matches A (readHist A) := by
  intro g
  have step (r : P) : g (d A r) =
      (if d A r=9 then 1 else 0)*g 9+
      (if d A r=10 then 1 else 0)*g 10+
      (if d A r=11 then 1 else 0)*g 11+
      (if d A r=12 then 1 else 0)*g 12+
      (if d A r=13 then 1 else 0)*g 13+
      (if d A r=14 then 1 else 0)*g 14+
      (if d A r=15 then 1 else 0)*g 15+
      (if d A r=16 then 1 else 0)*g 16 := by
    obtain ⟨a,b⟩ := rangeAll m u r
    generalize d A r=x at a b ⊢
    interval_cases x <;> simp
  unfold C
  rw [sum_congr rfl (fun i _ => step i)]
  simp only [sum_add_distrib,←sum_mul,←card_filter,Hist.ev,readHist]

def Hist.n (a : Hist) := a.ev (fun _ => 1)
def Hist.a (a : Hist) := a.ev l
def Hist.p (a : Hist) := a.ev w
def Hist.S (a : Hist) := a.ev sm + 2*a.ev mid
def Hist.Q (a : Hist) := a.ev q
def Hist.T (a : Hist) := 33+a.ev phi
def Hist.R (a : Hist) := a.ev output
def Hist.alpha (a : Hist) := a.ev lo
def Hist.mu (a : Hist) := a.ev mid
def Hist.gamma (a : Hist) := a.ev hi
def Hist.D (a : Hist) := a.ev (fun k => w k*k)
def Hist.pairs (a : Hist) := (52+a.a)/9-2
def Hist.U (a b : Hist) := 2*b.p.choose 3+a.pairs*b.p*b.ev fp+b.ev gp
def Hist.V (a b : Hist) := a.pairs*b.ev sp
def Hist.L (a b : Hist) := max (b.T+a.Q-2*a.mu) (b.R+a.alpha*b.p-a.a*b.p)
def Hist.H (a b : Hist) := a.gamma*b.a-a.Q
def Hist.slack (a b : Hist) := a.S-(b.T+a.Q)
def Hist.maxq (a : Hist) :=
  if 0<a.n16 then 7 else if 0<a.n15 then 6 else if 0<a.n14 then 5
  else if 0<a.n13 then 4 else if 0<a.n12 then 2 else 0

def Eligible (a : Hist) : Prop :=
  a.n=28 ∧ a.p=a.a+3 ∧ 2≤a.a ∧ a.ev fee≤17
def Fits (a b : Hist) : Prop :=
  b.T+a.Q≤a.S ∧ b.maxq≤a.a ∧
    14*a.L b+b.D+a.V b ≤ a.U b+70*a.alpha+2*a.mu+a.H b ∧
    18*a.L b+3*b.D+a.V b ≤ a.U b+112*a.alpha+8*(a.mu+a.gamma) ∧
    2*a.L b+b.D+a.V b ≤ a.U b+8*a.alpha+2*a.mu+a.H b

instance (a : Hist) : Decidable (Eligible a) := by unfold Eligible;infer_instance
instance (a b : Hist) : Decidable (Fits a b) := by unfold Fits;infer_instance

variable {a b : Hist}

theorem eligibility (ma : Matches A a) (m : total A=311) (p : 2≤C A l)
    (u : C A fee≤17) : Eligible a := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [Hist.n,←ma,C,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  · rw [Hist.p,Hist.a,←ma,←ma,posTotal m]
  · rw [Hist.a,←ma];exact p
  · rw [←ma];exact u

theorem maximal (h : Limits (tr A)) (ma : Matches A a) :
    (readHist (tr A)).maxq≤a.a := by
  have key (k : ℕ) (mk : 0<(univ.filter (fun j=>d (tr A) j=k)).card) :
      q k≤a.a := by
    obtain ⟨j,mj⟩ := card_pos.mp mk
    rw [←(mem_filter.mp mj).2,Hist.a,←ma]
    exact le_trans (qCap h j) (negCap _ j)
  unfold Hist.maxq readHist
  dsimp only
  split_ifs with v x y z u
  · exact key 16 v
  · exact key 15 x
  · exact key 14 y
  · exact key 13 z
  · exact key 12 u
  · omega

theorem numericLow (h : Limits A) (ht : Limits (tr A)) (m : total A=311)
    (ma : Matches A a) (mb : Matches (tr A) b) : a.L b≤lowSum A := by
  unfold Hist.L Hist.T Hist.Q Hist.mu Hist.R Hist.alpha Hist.p Hist.a
  unfold Matches at ma mb
  simp only [←ma,←mb]
  exact max_le (by have := lowFirst h m;omega) (by have := lowSecond ht;omega)

theorem numericHigh (h : Limits A) (ma : Matches A a) (mb : Matches (tr A) b) :
    highSum A≤a.H b := by
  unfold Hist.H Hist.gamma Hist.a Hist.Q
  unfold Matches at ma mb
  simp only [←ma,←mb]
  have := highGlobal h
  omega

theorem numericThree (f : Free A) (ma : Matches A a) (mb : Matches (tr A) b) :
    tripleSum A+a.V b≤a.U b := by
  unfold Hist.V Hist.U Hist.pairs Hist.p Hist.a
  unfold Matches at ma mb
  simp only [←ma,←mb]
  exact weighted f

theorem fitOne (f : Free A) (h : Limits A) (ht : Limits (tr A)) (m : total A=311)
    (ma : Matches A a) (mb : Matches (tr A) (readHist (tr A))) :
    Fits a (readHist (tr A)) := by
  let b := readHist (tr A)
  have lo0 : a.L b≤lowSum A := numericLow h ht m ma mb
  have hi0 : highSum A≤a.H b := numericHigh h ma mb
  have th : tripleSum A+a.V b≤a.U b := numericThree f ma mb
  have e1 : C A lo=a.alpha := ma _
  have e2 : C A mid=a.mu := ma _
  have e3 : C A hi=a.gamma := ma _
  have e4 : C (tr A) (fun k => w k*k)=b.D := mb _
  have q := cuts A
  rw [e1,e2,e3,e4] at q
  change Fits a b
  refine ⟨?_,maximal ht ma,by omega,by omega,by omega⟩
  unfold Hist.T Hist.Q Hist.S
  change 33+b.ev phi+a.ev D310.q ≤ a.ev sm + 2*a.ev mid
  rw [←show C (tr A) phi=b.ev phi from mb _,←ma,←ma,←ma]
  exact limitSum h m
#print axioms fitOne
end D310
