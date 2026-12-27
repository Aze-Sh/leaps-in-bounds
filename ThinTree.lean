import LimitsT
open Finset F5 Best
namespace Uneven
open Twelve
set_option maxHeartbeats 2800000
set_option maxRecDepth 6600
structure Marked (S : Finset V) (F : Family) : Prop where
  size : F.card=27
  lower : ∀ x ∈ S, 9 ≤ incid F x
  upper : ∀ x ∈ S, incid F x≤10

inductive Tree
  | c (z : ℕ)
  | low (j n z : ℕ)
  | high (j n z : ℕ)
  | edge (j : ℕ)
  | win (a b j key : ℕ)
  | b (x : ℕ) (yes no : Tree)

def run (d : Table) (cat : Bins) (s : Bucket) (m k : ℕ) : Tree → Bool
  | .c z => decide (0<k) && (m &&& unionMask d (digits (k-1) z) == m)
  | .low j n z => decide (j<12) && limited d m j true n z && decide (atIndex s j+n<9)
  | .high j n z => decide (j<12) && limited d m j false n z && decide (10+n<atIndex s j+k)
  | .edge j => decide (j<12) && decide (atIndex s j+k<9 ∨ 10<atIndex s j)
  | .win a b j key => Fast.patch 12 s cat a b j key
  | .b x y z => decide (x<d.size) && run d cat (name d x::s) (m &&& lane d x) (k-1) y &&
        run d cat s (m ^^^ (1 <<< x)) k z

variable {S : Finset V} {f : Fin 12 → V} {F Q : Family} {s : Bucket}
    {d : Table} {cat : Bins} {m k : ℕ}

theorem sound (hf : Labels S f) (T : Tree) (adj : adjacency d) (ok : valid d)
    (hard : Marked S F) (ap : apart Q) (sub : Q ⊆ F) (e : Q.card=k)
    (q : Full f (F \ Q) s) (r : inside f Q d m)
    (test : run d cat s m k T) : Listed 12 S F cat := by
  induction T generalizing Q s m k with
  | c z =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at test
    exfalso
    have t := colors hf adj ok ap r test.2
    omega
  | low j n z =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at test
    let i : Fin 12 := ⟨j,test.1.1⟩
    have b := few hf r i true test.1.2
    simp only [decide_eq_true_eq] at b
    change incid Q (f i) ≤ n at b
    have t := current hf q sub i
    have v := hard.lower _ (hf.2 i)
    exact False.elim <| test.2.not_ge (v.trans (t.symm.le.trans (Nat.add_le_add_left b _)))
  | high j n z =>
    exfalso
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at test
    let i : Fin 12 := ⟨j,test.1.1⟩
    have b := few hf r i false test.1.2
    simp only [decide_eq_false_iff_not] at b
    have w := card_filter_add_card_filter_not (s:=Q) (fun u => f i ∈ u)
    change incid Q (f i) + _ = Q.card at w
    have t := current hf q sub i
    change atIndex s j+incid Q (f i)=incid F (f i) at t
    have v := hard.upper _ (hf.2 i)
    omega
  | edge j =>
    exfalso
    rw [run,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at test
    let i : Fin 12 := ⟨j,test.1⟩
    have lo := hard.lower _ (hf.2 i)
    have hi := hard.upper _ (hf.2 i)
    have t := current hf q sub i
    change atIndex s j+incid Q (f i)=incid F (f i) at t
    have u : incid Q (f i) ≤ k := (card_filter_le _ _).trans e.le
    omega
  | win a b j key =>
    apply Fast.usePatch hf (p:=a) (q:=b) (j:=j) (id:=key) _ test
    intro x mx
    have v : rel f x ∈ (s.map (rel f)).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,mx,rfl⟩)
    rw [q.1] at v
    exact (mem_sdiff.mp v).1
  | b x y z ih jh =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at test
    by_cases a : rel f (name d x) ∈ Q
    · refine ih (Q:=Q.erase (rel f (name d x)))
        (fun u hu w hw => ap u (mem_erase.mp hu).2 w (mem_erase.mp hw).2)
        ((erase_subset _ _).trans sub) (by rw [card_erase_of_mem a,e])
        (addOne q sub _ a) ?_ test.1.2
      intro u mu
      obtain ⟨ne,m0⟩ := mem_erase.mp mu
      obtain ⟨i,hi,b,eq⟩ := r u m0
      refine ⟨i,hi,?_,eq⟩
      have edge := connects adj test.1.1 hi
        ((passOk hf.1 _ _).mpr (by rw [eq];exact ap _ a _ m0 ne.symm))
      simp [Nat.testBit_and,b,edge]
    · apply jh ap sub e q _ test.2
      intro u mu
      obtain ⟨i,hi,b,eq⟩ := r u mu
      have ne : x≠i := by rintro rfl;rw [eq] at a;contradiction
      exact ⟨i,hi,by simp [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,ne,b],eq⟩
#print axioms sound
end Uneven
