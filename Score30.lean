import Hard30
open Finset F5
namespace Best
set_option maxHeartbeats 2200000
variable {X : Finset V} {F : Family} {f : Fin 12 → V} {s : Bucket}

def Full (f : Fin 12 → V) (F : Family) (s : Bucket) : Prop :=
  (s.map (rel f)).toFinset = F ∧ s.length=F.card

theorem uniqueFull (q : Full f F s) : (s.map (rel f)).Nodup := by
  have z : (s.map (rel f)).toFinset.card = (s.map (rel f)).length := by
    rw [q.1,List.length_map,q.2]
  exact List.dedup_eq_self.mp ((List.dedup_sublist _).eq_of_length z)

theorem hitRel (a : Labels X f) (x : ℕ) (j : Fin 12) :
    f j ∈ rel f x ↔ x.testBit j := by
  simp [rel,mem_image,a.1.eq_iff,decode]

def atIndex (s : Bucket) (j : ℕ) := (s.filter (fun x => x.testBit j)).length
def pairIndex (s : Bucket) (j k : ℕ) := (s.filter (fun x => x.testBit j && x.testBit k)).length

theorem filterLen (q : Full f F s) (p : Finset V → Prop) [DecidablePred p] :
    (F.filter p).card = (s.filter (fun x => decide (p (rel f x)))).length := by
  have c := List.toFinset_card_of_nodup ((uniqueFull q).filter (fun u => decide (p u)))
  rw [List.toFinset_filter,q.1,List.filter_map,List.length_map] at c
  simpa [Function.comp_def] using c

theorem numCorrect (a : Labels X f) (q : Full f F s) (j : Fin 12) :
    atIndex s j = incid F (f j) := by
  unfold incid atIndex
  rw [filterLen q]
  congr 1
  apply List.filter_congr
  intro x _
  simp [hitRel a]

theorem pairCorrect (a : Labels X f) (q : Full f F s) (j k : Fin 12) :
    pairIndex s j k = (F.filter (fun u => f j ∈ u ∧ f k ∈ u)).card := by
  unfold pairIndex
  rw [filterLen q]
  congr 1
  apply List.filter_congr
  intro x _
  simp [hitRel a]

def countMask (p : ℕ → Bool) (n : ℕ) :=
  (List.range n).foldr (fun i v => if p i then (1 <<< i) ||| v else v) 0

theorem bitAt (p : ℕ → Bool) (n i : ℕ) : (countMask p n).testBit i = (decide (i<n) && p i) := by
  unfold countMask
  generalize e : List.range n = l
  rw [show decide (i<n) = decide (i ∈ l) by simp [← e]]
  clear e
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldr_cons,List.mem_cons]
    simp only [Nat.one_shiftLeft] at ih
    by_cases h : i=j
    · subst j
      cases w : p i <;> simp [w,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,ih]
    cases w : p j <;> simp [w,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,h,Ne.symm h,ih]

def score (s : Bucket) :=
  let t := countMask (fun j => atIndex s j == 10) 12
  (s.map (fun x => 6-pop x 12-pop (x &&& t) 12)).sum

theorem scoreCorrect (a : Labels X f) (q : Full f F s) :
    score s = ∑ u ∈ F, fine F u := by
  let t := countMask (fun j => atIndex s j == 10) 12
  have e : ∑ u ∈ F, fine F u = ((s.map (rel f)).map (fine F)).sum := by
    rw [← List.sum_toFinset _ (uniqueFull q),q.1]
  rw [e,List.map_map]
  dsimp only [score]
  congr 1
  apply List.map_congr_left
  intro x _
  have h : ((rel f x).filter (fun y => incid F y=10)) = rel f (x &&& t) := by
    rw [rel,rel,filter_image]
    congr 1
    ext j
    simp [decode,Nat.testBit_and,t,bitAt,Fin.isLt,numCorrect a q]
  change 6-pop x 12-pop (x &&& t) 12 = fine F (rel f x)
  unfold fine
  rw [h,rel,rel,card_image_of_injective _ a.1,card_image_of_injective _ a.1,decSize,decSize]
#print axioms scoreCorrect
end Best
