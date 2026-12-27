import Score30
open Finset F5
namespace Best
set_option maxHeartbeats 2500000
variable {X : Finset V} {F : Family} {f : Fin 12 → V} {s : Bucket} {u : ℕ}

def collision (s : Bucket) :=
  (List.range 12).any (fun j => (List.range j).any (fun k => decide (4 < pairIndex s j k)))
def solved (s : Bucket) := decide (score s < 12) || collision s

theorem unsolved (a : Labels X f) (q : Full f F s) (h : Hard X F) : solved s = false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,solved,Bool.or_eq_true,decide_eq_true_eq,scoreCorrect a q]
  rintro (v|v)
  · exact h.score.not_gt v
  obtain ⟨j,mj,t⟩ := List.any_eq_true.mp v
  obtain ⟨k,mk,p⟩ := List.any_eq_true.mp t
  have r := List.mem_range.mp mj
  have d := List.mem_range.mp mk
  let i : Fin 12 := ⟨j,r⟩
  let b : Fin 12 := ⟨k,lt_trans d r⟩
  have w := h.pair (f i) (a.2 _) (f b) (a.2 _) (fun e => d.ne (congrArg Fin.val (a.1 e).symm))
  rw [← pairCorrect a q] at w
  exact w.not_gt (of_decide_eq_true p)

def compulsory (s : Bucket) := countMask (fun j => atIndex s j == 9) 12
def banned (s : Bucket) := countMask (fun j => atIndex s j == 11) 12
def near (s : Bucket) :=
  (List.range 12).all fun j => decide (9 ≤ atIndex s j ∧ atIndex s j ≤ 11)
def screen (pool s : Bucket) : Bool :=
  !near s || pool.all (fun u =>
    (u &&& compulsory s != compulsory s) || (u &&& banned s != 0) ||
    !(s.all (pass 12 u)) || solved (u::s))

theorem stepIndex (a : Labels X f) (q : Full f F (u::s)) (h : Hard X F)
    {j : ℕ} (mj : j<12) :
    9 ≤ atIndex s j ∧ atIndex s j ≤ 11 ∧
      (atIndex s j = 9 → u.testBit j = true) ∧ (atIndex s j = 11 → u.testBit j = false) := by
  let i : Fin 12 := ⟨j,mj⟩
  have lo := h.lower (f i) (a.2 i)
  have hi := h.upper (f i) (a.2 i)
  rw [← numCorrect a q] at lo hi
  change 10 ≤ atIndex (u::s) j at lo
  change atIndex (u::s) j ≤ 11 at hi
  cases e : u.testBit j <;> simp [atIndex,e] at lo hi ⊢ <;> omega

theorem screenSound {pool : Bucket} (a : Labels X f) (q : Full f F (u::s)) (h : Hard X F)
    (mem : u ∈ pool) (ap : s.all (pass 12 u)) (test : screen pool s) : False := by
  have base : near s := List.all_eq_true.mpr (by
    intro j mj
    have r := stepIndex a q h (List.mem_range.mp mj)
    exact decide_eq_true ⟨r.1,r.2.1⟩)
  have v : u &&& compulsory s = compulsory s := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and,compulsory,bitAt]
    by_cases hj : j<12
    · by_cases k : atIndex s j=9
      · simp [hj,k,(stepIndex a q h hj).2.2.1 k]
      simp [hj,k]
    simp [hj]
  have w : u &&& banned s = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and,banned,bitAt]
    by_cases hj : j<12
    · by_cases k : atIndex s j=11
      · simp [hj,k,(stepIndex a q h hj).2.2.2 k]
      simp [hj,k]
    simp [hj]
  simp only [screen,base,Bool.not_true,Bool.false_or] at test
  have r := List.all_eq_true.mp test u mem
  simp [v,w,ap,unsolved a q h] at r

def closed (pool s : Bucket) :=
  decide (s.length=28) && FiniteList 12 s && screen pool s
theorem ruled {k} (d : Fast.Data X F) (h : Hard X F) (v : Finset V)
    (mv : v ∈ F) (size : v.card=k) (rep : Present 12 X (F.erase v) s)
    (test : closed (poolN 12 k) s) : False := by
  obtain ⟨g,hg,p⟩ := rep
  obtain ⟨z,mz,rfl⟩ := mkLabel hg d.size (d.sub _ mv) size
  simp only [closed,Bool.and_eq_true,decide_eq_true_eq] at test
  have eq : (s.map (rel g)).toFinset=F.erase (rel g z) := by
    apply eq_of_subset_of_card_le
    · intro w mw
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mw)
      exact p _ mx
    rw [howMany hg test.1.2,card_erase_of_mem mv,h.size,test.1.1]
  have q : Full g F (z::s) := by
    constructor
    · simp [eq,insert_erase mv]
    rw [List.length_cons,test.1.1,h.size]
  apply screenSound hg q h mz _ test.2
  exact List.all_eq_true.mpr fun y my => (passOk hg.1 z y).mpr
    (d.ap _ mv _ (mem_erase.mp (p y my)).2 (mem_erase.mp (p y my)).1.symm)
#print axioms ruled
end Best
