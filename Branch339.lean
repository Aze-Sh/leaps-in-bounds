import RCFast
import LightCheck
import MidCover
import CoverFast
open Finset
open F5 (Bucket mask pop popMask)
namespace Span
abbrev V := Fin 30
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

def Eligible (D : Bucket) (v : ℕ) :=
  ∀ a ∈ D, ∀ b ∈ D, a < b → (mask (v &&& (a &&& b))).card ≤ 2
def Admissible (D : Bucket) (J : Finset V) (g : V → ℕ) :=
  Ribbon.Clean D J g ∧ ∀ j ∈ J, Eligible D (g j)
def Worth (D : Bucket) (m t : ℕ) : Prop :=
  ∀ (J : Finset V) (g : V → ℕ), J.card=m → Admissible D J g →
    (∑ j ∈ J, (pop (g j) 28-10))≤m+t
def BoundIf (D : Bucket) (m t v : ℕ) : Prop :=
  ∀ (J : Finset V) (g : V → ℕ), J.card=m → Admissible D J g →
    ∀ x ∈ J,g x=v → (∑ j ∈ J, (pop (g j) 28-10))≤m+t
variable {D U X Y I : Bucket} {J K : Finset V} {g : V → ℕ} {m t v w : ℕ}

theorem restrict (h : Ribbon.Clean D J g) (p : K⊆J) : Ribbon.Clean D K g :=
  ⟨fun x a => h.1 _ (p a),fun x a y b => h.2.1 _ (p a) _ (p b),
    fun x a y b u c => h.2.2 _ (p a) _ (p b) _ (p c)⟩

theorem marked (a : Admissible D J g) {x} (mx : x ∈ J) :
    Admissible (g x::D) (J.erase x) g := by
  have t := (Ribbon.addGuard a.1 mx (r:=g x) (Nat.and_self _)).1
  refine ⟨t,?_⟩
  intro j mj s ms u mu lt
  obtain ⟨ne,m⟩ := mem_erase.mp mj
  rcases List.mem_cons.mp ms with rfl|l
  · rcases List.mem_cons.mp mu with rfl|r
    · omega
    rw [← Nat.and_assoc]
    exact a.1.2.1 _ m _ mx ne u r
  rcases List.mem_cons.mp mu with rfl|r
  · rw [Nat.and_comm s,← Nat.and_assoc]
    exact a.1.2.1 _ m _ mx ne s l
  exact a.2 j m s l u r lt

theorem ifChosen (full : Mid.Exhausts (v::D) X) (paint : Light.Passes (v::D) X w)
    (b : pop v 28-10+w≤m+t) : BoundIf D m t v := by
  intro J g width legal x mx eq
  subst v
  have p := marked legal mx
  let K := (J.erase x).filter fun j => 11 ≤ pop (g j) 28
  have sub : K⊆J.erase x := filter_subset _ _
  have s := restrict p.1 sub
  have ok (j) (mj : j ∈ K) : g j ∈ X :=
    full _ (s.1 _ mj) (by rw [← popMask];exact (mem_filter.mp mj).2) (p.2 j (sub mj))
  have z := paint K g (Ribbon.legal s ok)
  have q : (∑ j ∈ K, (pop (g j) 28-10)) =
      ∑ j ∈ J.erase x, (pop (g j) 28-10) := by
    apply sum_subset sub
    intro j mj no
    have v : ¬ 11 ≤ pop (g j) 28 := fun e => no (mem_filter.mpr ⟨mj,e⟩)
    omega
  rw [q] at z
  rw [← add_sum_erase _ _ mx]
  omega

def skip (X U : Bucket) := X.filter (fun x => !(U.contains x))
def exactList (X U Y I : Bucket) :=
  (I.all fun i => decide (i<Y.length)) &&
    decide (skip X U = I.map (Ribbon.item (Ribbon.values Y)))

theorem represented (s : Tall.Small Y) (p : exactList X U Y I) : skip X U ⊆ Y := by
  simp only [exactList,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at p
  intro x mx
  rw [p.2] at mx
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mx
  rw [Ribbon.entry s (p.1 _ mi)]
  exact List.getElem_mem _

theorem branch (full : Quick.Exhausts D X) (sub : skip X U ⊆ Y)
    (pay : Ribbon.Thin D Y t) (hi : ∀ v ∈ U, BoundIf D m t v) : Worth D m t := by
  intro J g width legal
  by_cases any : ∃ j ∈ J, g j ∈ U
  · obtain ⟨j,mj,h⟩ := any
    exact hi _ h J g width legal j mj rfl
  push Not at any
  let K := J.filter fun j => 12 ≤ pop (g j) 28
  have s := restrict legal.1 (show K ⊆ J from filter_subset _ _)
  have p (j) (mj : j ∈ K) : g j ∈ Y := by
    obtain ⟨m,h⟩ := mem_filter.mp mj
    have a := full _ (s.1 _ mj) (by rw [← popMask];exact h) (legal.2 _ m)
    exact sub (List.mem_filter.mpr ⟨a,by simp [any j m]⟩)
  have a := pay K g s p
  have y := sum_le_sum (s:=J) (f:=fun j => pop (g j) 28-10)
    (g:=fun j => 1+if 12≤pop (g j) 28 then pop (g j) 28-11 else 0)
    (by intro j _;split <;> omega)
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,width,mul_one] at y
  exact y.trans (Nat.add_le_add_left a m)

theorem uncut (full : Quick.Exhausts D Y) (pay : Ribbon.Thin D Y t) : Worth D m t :=
  branch full (U:=[]) (fun _ a => (List.mem_filter.mp a).1) pay (by simp)
#print axioms branch
end Span
