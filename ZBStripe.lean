import ZBLanes
open Finset
open Wider (b)
open Wider (Passes Legal Small)
open G30 (Pt)
open F5 (Bucket pop)
open G30 (conflicts mask has3)
namespace Narrow
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
def Clean (D : Bucket) (J : Finset Pt) (g : Pt → ℕ) :=
    (∀ i ∈ J, g i < b) ∧
    (∀ i ∈ J, ∀ j ∈ J, i≠j → ∀ z ∈ D, (mask (g i &&& g j &&& z)).card ≤ 2) ∧
    (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, i≠j → i≠k → j≠k → (mask (g i &&& g j &&& g k)).card ≤ 2)
def Thin (D Y : Bucket) (cap : ℕ) : Prop :=
    ∀ (J : Finset Pt) (g : Pt → ℕ), Clean D J g → (∀ j ∈ J, g j ∈ Y) →
      (∑ j ∈ J, (pop (g j) 29-11)) ≤ cap
variable {D Y : Bucket} {J : Finset Pt} {g : Pt → ℕ} {cap r n w t i : ℕ}

theorem legal (p : Clean D J g) (m : ∀ j ∈ J, g j ∈ Y) : Legal D Y J g := by
  refine ⟨fun i mi => ⟨m _ mi,p.1 _ mi⟩,?_,?_⟩
  · intro i mi j mj ne
    apply Bool.eq_false_iff.mpr
    intro eq
    obtain ⟨z,mz,h⟩ := List.any_eq_true.mp eq
    exact (p.2.1 _ mi _ mj ne _ mz).not_gt (G30.large
      (Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt (p.1 i mi))) h)
  intro i mi j mj k mk ne ik jk
  apply Bool.eq_false_iff.mpr
  intro h
  exact (p.2.2 _ mi _ mj _ mk ne ik jk).not_gt (G30.large
    (Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt (p.1 i mi))) h)

theorem plain (p : Passes D Y cap) : Thin D Y cap := fun _ _ c m => p _ _ (legal c m)
theorem down {x y} (e : r &&& y = r) :
    mask (x &&& r) ⊆ mask (x &&& y) := by
  intro a m
  have h := congrArg (fun z : ℕ => z.testBit a) e
  simp only [mask,mem_filter,Nat.testBit_and,Bool.and_eq_true] at m ⊢
  simp only [Nat.testBit_and,m.2.2,Bool.true_and] at h
  exact ⟨m.1,m.2.1,h⟩

theorem addGuard (p : Clean D J g) {i : Pt} (mi : i ∈ J) (e : r &&& g i = r) :
    Clean (r::D) (J.erase i) g ∧ ∀ j ∈ J.erase i, conflicts D r (g j)=false := by
  constructor
  · refine ⟨fun j m => p.1 _ (mem_erase.mp m).2,?_,
      fun _ a _ b _ c => p.2.2 _ (mem_erase.mp a).2 _ (mem_erase.mp b).2 _ (mem_erase.mp c).2⟩
    intro j mj k mk ne z mz
    obtain ⟨ij,v⟩ := mem_erase.mp mj
    obtain ⟨ik,u⟩ := mem_erase.mp mk
    rcases List.mem_cons.mp mz with rfl|m
    · exact (card_le_card (down e)).trans (p.2.2 _ v _ u _ mi ne ij ik)
    exact p.2.1 _ v _ u ne _ m
  intro j mj
  apply Bool.eq_false_iff.mpr
  intro c
  obtain ⟨ne,u⟩ := mem_erase.mp mj
  obtain ⟨z,mz,v⟩ := List.any_eq_true.mp c
  have sm := G30.large (Nat.and_le_left.trans_lt (Nat.and_le_right.trans_lt (p.1 j u))) v
  have h := p.2.1 i mi j u ne.symm z mz
  rw [Nat.and_assoc, Nat.and_comm r] at sm
  rw [Nat.and_assoc, Nat.and_comm (g i)] at h
  exact h.not_gt (sm.trans (card_le_card (down e)))

def Active (Y : Bucket) (n : ℕ) (J : Finset Pt) (g : Pt → ℕ) :=
    ∀ j ∈ J, ∃ i < n, item (values Y) i = g j
def Blocked (D Y : Bucket) (cap n : ℕ) : Prop :=
    ∀ (J : Finset Pt) (g : Pt → ℕ), Clean D J g → Active Y n J g →
      (∑ j ∈ J, (pop (g j) 29-11)) ≤ cap
def tail (Y : Bucket) (L : Bucket) := L.map (item (values Y))
def guard (Y : Bucket) (r w n t : ℕ) :=
  decide (r < b) && decide (t≤n) && decide (n≤Y.length) &&
    (List.range (n-t)).all fun j =>
      let v := item (values Y) (t+j)
      (r &&& v == r) && decide (pop v 29 ≤ 11+w)

theorem peel (hd : Small D) (s : Small Y) (h : guard Y r w n t)
    (c : w≤cap) {L : Bucket} (test : covers D Y r n L)
    (res : Passes (r::D) (tail Y L) (cap-w)) (rest : Blocked D Y cap t) : Blocked D Y cap n := by
  intro J g p v
  simp only [guard,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range,beq_iff_eq] at h
  by_cases early : Active Y t J g
  · exact rest _ _ p early
  unfold Active at early
  push Not at early
  obtain ⟨u,mu,ex⟩ := early
  obtain ⟨j,jm,eq⟩ := v _ mu
  have lo : t≤j := by by_contra! lt; exact ex _ lt eq
  have bnd := h.2 (j-t) (by omega)
  rw [show t+(j-t)=j by omega,eq] at bnd
  obtain ⟨q,d⟩ := addGuard p mu bnd.1
  have a : Legal (r::D) (tail Y L) (J.erase u) g := by
    apply legal q
    intro z mz
    obtain ⟨i,im,e⟩ := v _ (mem_erase.mp mz).2
    exact List.mem_map.mpr ⟨i,included hd s h.1.1.1 im h.1.2 test (by rw [e];exact d _ mz),e⟩
  have z := res _ _ a
  rw [← add_sum_erase _ _ mu]
  omega

theorem terminal (s : Small Y) (h : n≤Y.length) (c : Passes D (Y.take n) cap) :
    Blocked D Y cap n := by
  intro J g p v
  refine c _ _ (legal p ?_)
  intro x mx
  obtain ⟨i,hi,e⟩ := v x mx
  rw [← e,entry s (hi.trans_le h)]
  exact List.mem_take_iff_getElem.mpr ⟨i,by omega,rfl⟩

theorem finalRows (s : Small Y) (h : Blocked D Y cap Y.length) : Thin D Y cap := by
  intro J g p m
  apply h _ _ p
  intro x mx
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (m _ mx)
  exact ⟨i,hi,(entry s hi).trans e⟩
#print axioms peel
end Narrow
