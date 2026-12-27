import ChargeFull28
import CensusCheck28
open Finset
namespace Mark28

/-- Every leaf leads to an already checked upper bound. -/
def Clear (db : Vault) := ∀ i, G28.Avoid 12 19 (tile (db i))
def contents (db : Vault) := (List.range 65536).map (fun i => tile (db i))

theorem provePage {p : Instance} {n m d w y : ℕ}
    (a : complete p) (h : ready p n m d w) (t : tile y=p.rows) :
    Clear (page y) := by
  intro i
  rw [page,t]
  exact excludeAll a h

theorem zipClear {A B : Vault} (l : Clear A) (r : Clear B) : Clear (merge A B) := by
  intro i
  rw [merge]
  split
  · apply l
  apply r

theorem allListed {db : Vault} (h : Clear db) :
    ∀ s ∈ contents db, G28.Avoid 12 19 s := by
  intro s ms
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ms
  exact h i
#print axioms provePage
end Mark28
