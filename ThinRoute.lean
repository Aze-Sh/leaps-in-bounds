import ThinTree
open Finset F5 Best
namespace Uneven
open Twelve (Table adjacency valid equalNames name)
set_option maxHeartbeats 2900000
set_option maxRecDepth 11000
def Route (s : Bucket) (cat : Bins) : Prop :=
  ∀ (S : Finset V) (F : Family), Fast.Data S F → Marked S F → Fast.blocks F 4=16 →
    Present 12 S F s → Listed 12 S F cat

variable {d : Table} {s : Bucket} {cat : Bins} {T : Tree}

theorem easy (u : Fast.Move 4 16 16 s []) : Route s cat := by
  intro S F g _ eq r
  obtain ⟨v,m,_⟩ := u S F g eq.ge r
  simp at m

theorem byTree (list : FiniteList 12 s) (sz : s.length=11)
    (fives : s.all (fun x => pop x 12 == 5))
    (eq : equalNames d s) (adj : adjacency d) (ok : valid d)
    (test : run d cat s (2^d.size-1) 16 T) : Route s cat := by
  intro S F g hard fours rep
  obtain ⟨f,hf,p⟩ := rep
  let P := (s.map (rel f)).toFinset
  let Q := F.filter (fun u => u.card=4)
  have c : Q.card=16 := fours
  have sub : Q ⊆ F := filter_subset _ _
  have ap : apart Q := fun i mi j mj => g.ap _ (sub mi) _ (sub mj)
  have imageSub : P ⊆ F \ Q := by
    intro u mu
    obtain ⟨l,ml,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mu)
    refine mem_sdiff.mpr ⟨p _ ml,?_⟩
    have z : pop l 12=5 := beq_iff_eq.mp (List.all_eq_true.mp fives l ml)
    intro a
    have e := (mem_filter.mp a).2
    rw [rel,card_image_of_injective _ hf.1,decSize,z] at e
    contradiction
  have q : Full f (F \ Q) s := by
    have size : P.card=11 := (howMany hf list).trans sz
    have x : (F \ Q).card=11 := by rw [card_sdiff_of_subset sub,hard.size,c]
    exact ⟨eq_of_subset_of_card_le imageSub (x.le.trans size.ge),sz.trans x.symm⟩
  apply sound hf T adj ok hard ap sub c q _ test
  intro x mx
  obtain ⟨a,ma,e⟩ := mkLabel hf g.size (g.sub _ (sub mx)) (mem_filter.mp mx).2
  have v : a ∈ candidates 12 4 s := List.mem_filter.mpr ⟨ma,
    List.all_eq_true.mpr fun y my => (passOk hf.1 _ _).mpr (by
      rw [e]
      apply g.ap _ (sub mx) _ (p y my)
      intro z
      have m := imageSub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,my,rfl⟩))
      exact (mem_sdiff.mp m).2 (z ▸ mx))⟩
  rw [of_decide_eq_true eq] at v
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp v
  have z := List.mem_range.mp mj
  exact ⟨j,z,by simp [Nat.testBit_two_pow_sub_one,z],e⟩
#print axioms byTree
end Uneven
