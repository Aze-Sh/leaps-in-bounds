import GraphT
import Remainder30
open Finset F5 Best
namespace Twelve
set_option maxHeartbeats 1900000
variable {S : Finset V} {f : Fin 12 → V} {F Q : Family} {s : Bucket}
    {d : Table} {m n z : ℕ}

def labels : ℕ → ℕ → Bucket
| 0,_ => []
| n+1,c => (c &&& 127):: labels n (c >>> 7)
def cover (L : Bucket) := L.foldr (fun i v => (1 <<< i) ||| v) 0
theorem labelsLength (n z) : (labels n z).length=n := by
  induction n generalizing z <;> simp_all [labels]
theorem coverHit {L : Bucket} {i} (h : (cover L).testBit i) : i ∈ L := by
  induction L with
  | nil => simp [cover] at h
  | cons a l ih =>
    change (1 <<< a ||| cover l).testBit i = true at h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at h
    exact List.mem_cons.mpr (h.imp Eq.symm ih)

def place (d : Table) (j : ℕ) (b : Bool) :=
  countMask (fun i => (name d i).testBit j == b) d.size
def limited (d : Table) (m j : ℕ) (b : Bool) (n z : ℕ) :=
  let pool := m &&& place d j b
  pool &&& cover (labels n z) == pool

theorem few (hf : Labels S f) (r : inside f Q d m) (j : Fin 12) (b : Bool)
    (test : limited d m j b n z) :
    (Q.filter (fun u => decide (f j ∈ u) = b)).card ≤ n := by
  have v : (Q.filter (fun u => decide (f j ∈ u) = b)) ⊆
      ((labels n z).map (fun i => rel f (name d i))).toFinset := by
    intro u mu
    obtain ⟨a,t⟩ := mem_filter.mp mu
    obtain ⟨i,hi,mi,e⟩ := r _ a
    rw [← e] at t
    have h : (name d i).testBit j = b := by simpa [hitRel hf] using t
    have eq : ((m &&& place d j b) &&& cover (labels n z)) = m &&& place d j b :=
      beq_iff_eq.mp test
    have c := congrArg (fun y : ℕ => y.testBit i) eq
    simp [Nat.testBit_and,mi,place,bitAt,h,hi] at c
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,coverHit c,e⟩)
  have q := (card_le_card v).trans (List.toFinset_card_le _)
  rwa [List.length_map,labelsLength] at q

theorem current (hf : Labels S f) (q : Full f (F \ Q) s) (sub : Q ⊆ F) (j : Fin 12) :
    atIndex s j + incid Q (f j) = incid F (f j) := by
  have u : Disjoint (F \ Q) Q := disjoint_left.mpr (fun _ h t => (mem_sdiff.mp h).2 t)
  rw [numCorrect hf q]
  unfold incid
  rw [← card_union_of_disjoint (disjoint_filter_filter u),← filter_union,sdiff_union_of_subset sub]

theorem addOne (q : Full f (F \ Q) s) (sub : Q ⊆ F) (x) (a : rel f x ∈ Q) :
    Full f (F \ Q.erase (rel f x)) (x::s) := by
  have no : rel f x ∉ F \ Q := fun t => (mem_sdiff.mp t).2 a
  rw [sdiff_erase (sub a)]
  refine ⟨?_,?_⟩
  · rw [List.map_cons,List.toFinset_cons,q.1]
  rw [List.length_cons,card_insert_of_notMem no,q.2]

#print axioms few
end Twelve
