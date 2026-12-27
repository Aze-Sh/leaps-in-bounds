import Labels119
open Finset F5 Best
namespace Uneven
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
structure Ticket where
  tag : ℕ
  forward : ℕ
  backward : ℕ
  index : ℕ
  order : ℕ

def balanced (s : Bucket) :=
  (List.range 12).all fun j => decide (9≤atIndex s j ∧ atIndex s j≤10)
def clean (s : Bucket) (cards : List Ticket) :=
  decide (s.length=26) && FiniteList 12 s &&
  (poolN 12 3).all (fun z => !(s.all (pass 12 z)) || !balanced (z::s) ||
    cards.any (fun w => z==w.tag && Fast.patch 12 (z::s) three w.forward w.backward w.index w.order))
def Extra (s : Bucket) : Prop :=
  ∀ (X : Finset V) (F : Family), Fast.Data X F → Marked X F →
    ∀ v ∈ F, v.card=3 → Present 12 X (F.erase v) s → Listed 12 X F three

theorem applyClean {s : Bucket} {cards : List Ticket} (test : clean s cards) : Extra s := by
  intro X F d h u mu size rep
  obtain ⟨g,hg,p⟩ := rep
  obtain ⟨z,mz,rfl⟩ := mkLabel hg d.size (d.sub _ mu) size
  simp only [clean,Bool.and_eq_true,decide_eq_true_eq] at test
  have eq : (s.map (rel g)).toFinset=F.erase (rel g z) := by
    apply eq_of_subset_of_card_le
    · intro w mw
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mw)
      exact p _ mx
    rw [howMany hg test.1.2,card_erase_of_mem mu,h.size,test.1.1]
  have q : Full g F (z::s) := by
    constructor
    · simp [eq,insert_erase mu]
    rw [List.length_cons,test.1.1,h.size]
  have legal : s.all (pass 12 z) := List.all_eq_true.mpr fun y my => (passOk hg.1 z y).mpr
    (d.ap _ mu _ (mem_erase.mp (p y my)).2 (mem_erase.mp (p y my)).1.symm)
  have b : balanced (z::s) := by
    refine List.all_eq_true.mpr (fun j mj => ?_)
    let i : Fin 12 := ⟨j,List.mem_range.mp mj⟩
    apply decide_eq_true
    change 9 ≤ atIndex (z::s) i ∧ atIndex (z::s) i ≤ 10
    rw [numCorrect hg q]
    exact ⟨h.lower _ (hg.2 i),h.upper _ (hg.2 i)⟩
  have t := List.all_eq_true.mp test.2 z mz
  simp only [legal,b,Bool.not_true,Bool.false_or] at t
  obtain ⟨c,_,v⟩ := List.any_eq_true.mp t
  rw [Bool.and_eq_true] at v
  obtain ⟨_,ok⟩ := v
  apply Fast.usePatch hg _ ok
  intro x mx
  rw [← q.1]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,mx,rfl⟩)
#print axioms applyClean
end Uneven
