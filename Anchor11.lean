import Color11
open Finset Quick
open F5 (Bucket Bins conflicts has3 pop)
open Even (Legal Firm Passes Reward Small)
namespace Bit11
set_option maxHeartbeats 550000
set_option maxRecDepth 20000
variable {D Y R : Bucket} {C : Bins} {n p g r w k : ℕ}

def Safe (D Y : Bucket) (r w : ℕ) := w≤16 ∧ Even.Passes D (Even.group D Y r) (16-w)
def Enough (D Y : Bucket) (solid : Bool) :=
  ∀ (J : Finset Even.V) (v : Even.V→ℕ), Firm D Y J v →
    (solid=true → ∃ i∈J,12≤pop (v i) 28) →
    (∑ i∈J,(pop (v i) 28-10)) ≤ 16

theorem atRoot (s : Source D Y n p g)
    (t : I11.target D n p g r w C) : Safe D Y r w := by
  simp only [I11.target,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨size,cap⟩,a⟩ := t
  rw [activeOk s size] at a
  refine ⟨cap,?_⟩
  intro J v e
  have rows (i) (mi : i∈J) :
      ∃ x:ℕ,x<n ∧ I11.pix p x=v i ∧ hidden D p r x=0 := by
    obtain ⟨h,no⟩ := List.mem_filter.mp (e.1 i mi).1
    rw [←sourceMap s] at h
    obtain ⟨j,mj,val⟩ := List.mem_map.mp h
    refine ⟨j,List.mem_range.mp mj,val,?_⟩
    have z : conflicts D r (v i)=false := by simpa using no
    simp [hidden,val,z]
  choose! u hu using rows
  exact sound s (Nat.sub_le _ _) (by intro i _;unfold hidden;split <;> decide) a hu e.2.1

theorem anchor {J : Finset Even.V} {v : Even.V→ℕ} {i : Even.V}
    (f : Firm D Y J v) (hit : i∈J) (a : r &&& v i=r)
    (bound : pop (v i) 28-10≤w) (check : Safe D Y r w) :
    (∑ j∈J,(pop (v j) 28-10))≤16 := by
  obtain ⟨e,d⟩ := f
  have q : Legal D (Even.group D Y r) (J.erase i) v := by
    refine ⟨?_,fun j m k u => e.2.1 _ (mem_erase.mp m).2 _ (mem_erase.mp u).2,?_⟩
    · intro j mj
      obtain ⟨ne,m⟩ := mem_erase.mp mj
      have h := e.1 j m
      exact ⟨List.mem_filter.mpr ⟨h.1,by simp [d i hit j m ne.symm r a]⟩,h.2⟩
    exact fun x mx y my z mz => e.2.2 _ (mem_erase.mp mx).2 _ (mem_erase.mp my).2 _ (mem_erase.mp mz).2
  obtain ⟨max,c⟩ := check
  have u := c _ _ q
  rw [←add_sum_erase _ _ hit]
  omega

def fall (D Y : Bucket) (p : ℕ) (R : Bucket) :=
  ∀ x∈R, Safe D Y (I11.pix p x) (pop (I11.pix p x) 28-10)

theorem residue (s : Source D Y n p g) (c : I11.rem D n p g R C)
    (out : fall D Y p R) : Enough D Y false := by
  intro J v f _
  have has (i) (mi : i∈J) : ∃ x,x<n ∧ I11.pix p x=v i := by
    have z := (f.1.1 i mi).1
    rw [←sourceMap s] at z
    obtain ⟨x,mx,eq⟩ := List.mem_map.mp z
    exact ⟨x,List.mem_range.mp mx,eq⟩
  choose! u hu using has
  by_cases hit : ∃ i∈J,u i∈R
  · obtain ⟨i,mi,inr⟩ := hit
    have b := out _ inr
    rw [(hu _ mi).2] at b
    exact anchor f mi (Nat.and_self _) le_rfl b
  push Not at hit
  simp only [I11.rem,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at c
  have a := c.2
  rw [flagsPack c.1,packScale] at a
  exact sound (u:=u) s le_rfl (by intro i _;unfold mark;split <;> decide) a
    (fun i mi=>⟨(hu _ mi).1,(hu _ mi).2,by simp [mark,hit _ mi]⟩) f.1.2.1

def Roots (D Y : Bucket) (rs : List (ℕ×ℕ)) :=
  ∀ a∈rs,Safe D Y a.1 a.2

theorem heavy {rs : List (ℕ×ℕ)} (c : Even.tested Y rs)
    (good : Roots D Y rs) : Enough D Y true := by
  intro J v f ask
  obtain ⟨i,mi,ge⟩ := ask rfl
  have a := List.all_eq_true.mp c _ (f.1.1 i mi).1
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at a
  obtain ⟨r,mr,h⟩ := a.resolve_left (by omega)
  simp only [Even.covers,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact anchor f mi h.1 (by omega : pop (v i) 28-10≤r.2) (good r mr)

theorem sharpen {W : Bucket} (s : Even.Small D)
    (c : Even.paint D Y W (k+1)) (last : W.all fun v=>decide (v<2^k)) :
    Even.Passes D Y k := by
  simp only [Even.paint,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at c
  apply Even.tiledSound (W:=W)
  · simp only [Even.paid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    refine ⟨c.1.1,?_⟩
    intro z mz
    have x : z.2<2^k := of_decide_eq_true (List.all_eq_true.mp last z.2 (List.of_mem_zip mz).2)
    have v := c.1.2 _ mz
    rw [show pop z.2 (k+1)=pop z.2 k+((z.2 >>> k) &&& 1) by rw [F5.pop],show ((z.2 >>> k) &&& 1)=0 by
      rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt x];rfl,Nat.add_zero] at v
    exact v
  intro j mj
  have small (z) (mz : z∈Even.members Y W j) : z<b := by
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mz
    exact (c.1.2 _ (List.mem_filter.mp mv).1).1
  exact gridSound small small s (c.2 j (by omega))
#print axioms sharpen
#print axioms residue
#print axioms heavy
end Bit11
