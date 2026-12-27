import AnchorT
import Subtract30
import MakeHard
import Move28
open Finset F5
namespace Twelve
open Fast (blocks Data)
set_option maxHeartbeats 2800000
variable {X : Finset V} {F : Family}
theorem star10 (d : Data X F) (h : 10 ≤ blocks F 5) : Listed 12 X F stars12 := by
  let P := F.filter fun u => u.card=5
  change 10 ≤ P.card at h
  obtain ⟨x,mx,high⟩ : ∃ x ∈ X, 5 ≤ (P.filter fun u => x ∈ u).card := by
    by_contra! bad
    have a := sum_le_card_nsmul X (Z.load P id) 4 (fun x mx => Nat.le_of_lt_succ (bad _ mx))
    have b (u) (mu : u ∈ P) : (id u).card=5 := (mem_filter.mp mu).2
    rw [smul_eq_mul,d.size,Z.loadTotal (B:=id) (fun i mi => d.sub i (mem_filter.mp mi).1),Z.weight,sum_congr rfl b,
        sum_const,smul_eq_mul] at a
    omega
  have sub : P.filter (x ∈ ·) ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have a : AllOf true 12 X (P.filter (x ∈ ·)) :=
    ⟨⟨d.size,fun i mi j mj => d.ap i (sub mi) j (sub mj),
      fun i mi => ⟨d.sub i (sub mi),(mem_filter.mp (mem_filter.mp mi).1).2⟩⟩,
      high,fun _ => ⟨x,mx,fun i mi => (mem_filter.mp mi).2⟩⟩
  exact listedMono (classify12 a) sub


open Best (Cover10 Better Away)
theorem finish (cover : Cover10) (improved : Better) (routes : Sharp.Routes)
    (two : Away goals12 2) (trip : Away Fast.endList 3) (six ten : Bins)
    (first : ∀ s ∈ stars12, Pass28.Move 12 5 1 6 s six)
    (next : ∀ s ∈ six, Pass28.Move 12 5 4 10 s ten)
    (last : ∀ s ∈ ten, Fails s) : ¬ZGoal 30 3 348 := by
  intro ex
  obtain ⟨A,f,m⟩ := R2.exactWeight 30 348 ex
  obtain ⟨X,B,h,hx,w,sm,hard⟩ := Best.makeHard cover improved f m
  have lo := Best.highOnly routes trip two h hx w hard
  obtain ⟨p,q⟩ := Best.splitCounts h w sm lo
  have d := Sharp.hist h hx
  have t : Pass28.Data 12 X (univ.image B) := ⟨d.size,d.sub,d.ap⟩
  have a := star10 d p.ge
  have b := Pass28.go t a (by omega) first
  obtain ⟨s,ms,present⟩ := Pass28.go t b p.ge next
  exact last s ms X _ d hard q present
#print axioms finish
end Twelve
