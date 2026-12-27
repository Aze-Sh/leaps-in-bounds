import Direct28
open Finset
open F5 (Bucket pop conflicts)
namespace Even
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
def Firm (D Y : Bucket) (J : Finset V) (g : V → ℕ) : Prop :=
  Legal D Y J g ∧
    ∀ x ∈ J, ∀ y ∈ J, x ≠ y → ∀ r : ℕ, r &&& g x = r → conflicts D r (g y)=false

def Reward (n : ℕ) (D Y : Bucket) (cap : ℕ) : Prop :=
  ∀ (J : Finset V) (g : V → ℕ), J.card≤28-n → Firm D Y J g →
    (∑ i ∈ J, (pop (g i) 28-10)) ≤ cap

def group (D Y : Bucket) (r : ℕ) := Y.filter (fun a => !conflicts D r a)
def covers (v : ℕ) (rw : ℕ × ℕ) :=
  (rw.1 &&& v == rw.1) && decide (pop v 28≤10+rw.2)

def tested (Y : Bucket) (rs : List (ℕ × ℕ)) :=
  Y.all fun v => decide (pop v 28 ≤ 11) || rs.any (covers v)

variable {D Y : Bucket} {cap n : ℕ}

theorem plain (t : Passes D Y cap) : Reward n D Y cap := fun _ _ _ ok => t _ _ ok.1

theorem share {rs : List (ℕ × ℕ)} (maxCap : 28-n≤cap) (c : tested Y rs)
    (cost : ∀ r ∈ rs, r.2 ≤ cap ∧ Passes D (group D Y r.1) (cap-r.2)) :
    Reward n D Y cap := by
  intro J g width firm
  obtain ⟨p,u⟩ := firm
  by_cases low : ∀ i ∈ J, pop (g i) 28 ≤ 11
  · have w := sum_le_sum (s:=J) (f:=fun i => pop (g i) 28-10)
      (g:=fun _ => 1) (fun i m => by have := low i m;omega)
    rw [sum_const,smul_eq_mul,mul_one] at w
    exact w.trans (width.trans maxCap)
  push Not at low
  obtain ⟨i,mi,h⟩ := low
  have a := List.all_eq_true.mp c _ (p.1 i mi).1
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at a
  obtain ⟨r,mr,v⟩ := a.resolve_left h.not_ge
  simp only [covers,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at v
  obtain ⟨bound,good⟩ := cost r mr
  have q : Legal D (group D Y r.1) (J.erase i) g := by
    refine ⟨?_,fun j m k n => p.2.1 _ (mem_erase.mp m).2 _ (mem_erase.mp n).2,?_⟩
    · intro j mj
      obtain ⟨ne,m⟩ := mem_erase.mp mj
      have b := p.1 j m
      exact ⟨List.mem_filter.mpr ⟨b.1,by simp [u i mi j m ne.symm _ v.1]⟩,b.2⟩
    exact fun a ma b mb d md => p.2.2 _ (mem_erase.mp ma).2 _ (mem_erase.mp mb).2 _ (mem_erase.mp md).2
  have t := good _ _ q
  rw [← add_sum_erase _ _ mi]
  omega
#print axioms share
end Even
