import RouteFast
open Finset F5
namespace Twelve
set_option maxHeartbeats 2600000
set_option maxRecDepth 4200

structure Table where
  size : ℕ
  names : ℕ
  lanes : ℕ
  groups : ℕ

def name (d : Table) (i : ℕ) := d.names >>> (12*i) &&& 4095
def lane (d : Table) (i : ℕ) := d.lanes >>> (128*i) &&& (2^128-1)
def group (d : Table) (j : ℕ) := d.groups >>> (128*j) &&& (2^128-1)
def equalNames (d : Table) (s : Bucket) :=
  decide (candidates 12 4 s = (List.range d.size).map (name d))
def adjacency (d : Table) :=
  (List.range d.size).all fun i => (List.range d.size).all fun j =>
    (lane d i).testBit j || !pass 12 (name d i) (name d j)
def valid (d : Table) :=
  (List.range 512).all fun j =>
    (List.range d.size).all fun i =>
      !(group d j).testBit i || (lane d i &&& group d j == 0)

def digits : ℕ → ℕ → Bucket
  | 0, _ => []
  | n+1, c => (c &&& 511)::digits n (c >>> 9)

def unionMask (d : Table) (a : Bucket) := a.foldr (fun i m => group d i ||| m) 0
theorem lengthDigits (n c) : (digits n c).length = n := by
  induction n generalizing c <;> simp_all [digits]
theorem smallDigits {n c j} (h : j ∈ digits n c) : j<512 := by
  induction n generalizing c with
  | zero => simp [digits] at h
  | succ n ih =>
    rw [digits,List.mem_cons] at h
    rcases h with rfl|m
    · exact Nat.lt_succ_of_le Nat.and_le_right
    exact ih m

variable {S : Finset F5.V} {f : Fin 12 → F5.V} {F Q : Family} {s : Bucket} {cat : Bins}
  {d : Table} {a : Bucket} {m k : ℕ}

theorem covered {i} (t : (unionMask d a).testBit i) :
    ∃ z ∈ a, (group d z).testBit i = true := by
  induction a with
  | nil => simp [unionMask] at t
  | cons x a ih =>
    change (group d x ||| unionMask d a).testBit i = true at t
    rw [Nat.testBit_or,Bool.or_eq_true] at t
    rcases t with h|h
    · exact ⟨x,by simp,h⟩
    obtain ⟨y,my,r⟩ := ih h
    exact ⟨y,by simp [my],r⟩

theorem connects (ok : adjacency d) {i j : ℕ} (hi : i<d.size) (hj : j<d.size)
    (e : pass 12 (name d i) (name d j)) : (lane d i).testBit j = true := by
  have y := List.all_eq_true.mp (List.all_eq_true.mp ok _ (List.mem_range.mpr hi)) _ (List.mem_range.mpr hj)
  simpa [e] using y

theorem independent (ok : valid d) {i j u} (hi : i<d.size) (hu : u<512)
    (a : (group d u).testBit i) (b : (group d u).testBit j) :
    (lane d i).testBit j = false := by
  have y := List.all_eq_true.mp (List.all_eq_true.mp ok _ (List.mem_range.mpr hu)) _ (List.mem_range.mpr hi)
  have z : lane d i &&& group d u = 0 := by simpa [a] using y
  have t := congrArg (fun v : ℕ => v.testBit j) z
  simpa [Nat.testBit_and,b] using t

def inside (f : Fin 12 → F5.V) (Q : Family) (d : Table) (m : ℕ) : Prop :=
  ∀ x ∈ Q, ∃ i < d.size, m.testBit i = true ∧ rel f (name d i)=x

theorem colors (hf : Labels S f) (g : adjacency d) (v : valid d) (ap : apart Q)
    (r : inside f Q d m) {n c : ℕ}
    (test : m &&& unionMask d (digits n c) = m) : Q.card ≤ n := by
  let a := digits n c
  have h (x) (mx : x ∈ Q) : ∃ z ∈ a.toFinset, ∃ i < d.size,
      (group d z).testBit i = true ∧ rel f (name d i)=x := by
    obtain ⟨i,hi,b,e⟩ := r _ mx
    have p := congrArg (fun y : ℕ => y.testBit i) test
    simp only [Nat.testBit_and,b,Bool.true_and] at p
    obtain ⟨z,mz,l⟩ := covered p
    exact ⟨z,List.mem_toFinset.mpr mz,i,hi,l,e⟩
  choose! t ht es using h
  have f0 : Q.card ≤ a.toFinset.card := by
    apply card_le_card_of_injOn t ht
    intro x mx y my eq
    by_contra ne
    obtain ⟨i,hi,p,ex⟩ := es x mx
    obtain ⟨j,hj,q,ey⟩ := es y my
    rw [← eq] at q
    have z := independent v hi (smallDigits (n:=n) (c:=c) (List.mem_toFinset.mp (ht _ mx))) p q
    have b := connects g hi hj ((passOk hf.1 _ _).mpr (by rw [ex,ey];exact ap x mx y my ne))
    rw [z] at b
    contradiction
  exact (f0.trans a.toFinset_card_le).trans (lengthDigits n c).le
end Twelve
