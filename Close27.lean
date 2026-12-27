import Basis27
import Payout27
open Finset Z R2
namespace G27
open R4 (Good)
set_option maxHeartbeats 2800000
set_option maxRecDepth 64000
structure Outside : Prop where
  ten : ∀ v ∈ G27.ten, Exposed 10 104 9 v
  full : ∀ v ∈ G27.full, Exposed 11 110 12 v
  eleven : ∀ v ∈ G27.eleven, Exposed 11 109 13 v
  twelve : ∀ v ∈ G27.twelve, Exposed 12 116 15 v

theorem localBound (r : Rated.Paths) (u : Pass28.Cases) (v : Outside)
    (A : Mat27) (f : Free A) (m : total A=294) (i : Pt) : R4.Good A i := by
  by_contra bad
  let X := (row A i).image up
  let I := (univ.erase i).image up
  let B := liftB (fun j => row A i ∩ row A j)
  obtain ⟨pk,w,rep⟩ := renumber (packRow A f i)
  change Pack X I B at pk
  change weight I B = cost A i at w
  change I.image B=project A i (row A i) up at rep
  have k : X.card=d A i := card_image_of_injective _ inj
  have sz : I.card=26 := by unfold I;rw [card_image_of_injective _ inj];simp
  have g := splitMass A i (row A i)
  rw [occCost,m] at g
  change 294 ≤ d A i + cost A i + 10*(27-d A i)+extra A i (row A i) at g
  rcases R4.ordinary (noNine r) A f i bad with ⟨a,z⟩|⟨a,z⟩|⟨a,z⟩
  · obtain ⟨s,ms,h⟩ := basis10 r pk (k.trans a) sz (w.trans z)
    rw [rep] at h
    have := (v.ten _ ms A f i a z h).resolve_left bad
    omega
  · rcases basis11 r u pk (k.trans a) sz (by omega) with ⟨e,s,ms,h⟩|⟨e,s,ms,h⟩
    · rw [rep] at h
      have := (v.eleven _ ms A f i a (w.symm.trans e) h).resolve_left bad
      omega
    rw [rep] at h
    have := (v.full _ ms A f i a (w.symm.trans e) h).resolve_left bad
    omega
  · obtain ⟨s,ms,h⟩ := (classify12 r pk (k.trans a) sz (w.trans z)).1
    rw [rep] at h
    have := (v.twelve _ ms A f i a z h).resolve_left bad
    omega

theorem finish (r : Rated.Paths) (u : Pass28.Cases) (v : Outside) : ¬ ZGoal 27 3 294 := by
  intro ex
  obtain ⟨A,f,m⟩ := exactWeight 27 294 ex
  have z := R4.enough27 (localBound r u v A f m) (localBound r u v (tr A) (trFree f) ((trTotal _).trans m))
  omega
#print axioms finish
end G27
