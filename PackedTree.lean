import PackedGraph
open Finset F5
namespace Packed
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

inductive Tree
  | c (z : ℕ)
  | w (p q j id : ℕ)
  | b (x : ℕ) (yes no : Tree)

def run (d : Table) (cat : Bins) (s : Bucket) (m k : ℕ) : Tree → Bool
  | .c z => decide (0<k) && (m &&& unionMask d (digits (k-1) z) == m)
  | .w u v j id => Fast.patch 11 s cat u v j id
  | .b x y z => decide (x < d.size) && run d cat (name d x::s) (m &&& lane d x) (k-1) y &&
        run d cat s (m ^^^ (1 <<< x)) k z

variable {S : Finset F5.V} {f : Fin 11 → F5.V} {F Q : Family} {s : Bucket} {cat : Bins}
  {d : Table} {m k : ℕ}

theorem sound (hf : Labels S f) (T : Tree) (adj : adjacency d) (ok : valid d)
    (ap : apart Q) (sub : Q ⊆ F) (e : Q.card=k)
    (v : already f F s) (r : inside f Q d m)
    (test : run d cat s m k T) : Listed 11 S F cat := by
  induction T generalizing Q s m k with
  | c z =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at test
    have t := colors hf adj ok ap r test.2
    omega
  | w u w j id => exact Fast.usePatch hf v (p:=u) (q:=w) (j:=j) (id:=id) test
  | b x y z ih jh =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at test
    by_cases a : rel f (name d x) ∈ Q
    · refine ih (Q:=Q.erase (rel f (name d x)))
        (fun u hu w hw => ap u (mem_erase.mp hu).2 w (mem_erase.mp hw).2)
        ((erase_subset _ _).trans sub) (by rw [card_erase_of_mem a,e]) ?_ ?_ test.1.2
      · intro t mt
        rcases List.mem_cons.mp mt with rfl|m
        · exact sub a
        exact v _ m
      · intro u mu
        obtain ⟨ne,m0⟩ := mem_erase.mp mu
        obtain ⟨i,hi,b,eq⟩ := r u m0
        refine ⟨i,hi,?_,eq⟩
        have edge := connects adj test.1.1 hi
          ((passOk hf.1 _ _).mpr (by rw [eq];exact ap _ a _ m0 ne.symm))
        simp [Nat.testBit_and,b,edge]
    · apply jh ap sub e v _ test.2
      intro u mu
      obtain ⟨i,hi,b,eq⟩ := r u mu
      have ne : x≠i := by rintro rfl;rw [eq] at a;contradiction
      exact ⟨i,hi,by simp [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,ne,b],eq⟩

def route (s : Bucket) (cat : Bins) : Prop :=
  ∀ (S : Finset F5.V) (F Q : Family), fixed 11 4 S Q → Q.card=25 → Q ⊆ F →
    ∀ L : Family, L ⊆ F → (∀ u ∈ Q, ∀ v ∈ L, (u ∩ v).card ≤ 2) →
      Present 11 S L s → Listed 11 S F cat

theorem proveRoute {t : Tree} (eq : equalNames d s) (adj : adjacency d) (ok : valid d)
    (test : run d cat s (2^d.size-1) 25 t) : route s cat := by
  intro S F Q q card sub L ls cross present
  obtain ⟨f,hf,p⟩ := present
  apply sound hf t adj ok q.2.1 sub card (fun _ m => ls (p _ m)) _ test
  intro x mx
  obtain ⟨a,ma,e⟩ := mkLabel hf q.1 (q.2.2 _ mx).1 (q.2.2 _ mx).2
  have v : a ∈ candidates 11 4 s := List.mem_filter.mpr ⟨ma,
    List.all_eq_true.mpr fun y my => (passOk hf.1 _ _).mpr
      (by rw [e];exact cross _ mx _ (p _ my))⟩
  rw [of_decide_eq_true eq] at v
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp v
  have z := List.mem_range.mp mj
  exact ⟨j,z,by simp [Nat.testBit_two_pow_sub_one,z],e⟩
#print axioms proveRoute
end Packed
