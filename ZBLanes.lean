import WideCheckHeavy
open Finset Wider
open F5 (Bucket pop)
open G30 (conflicts mask)
namespace Narrow
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800
def values (Y : Bucket) := pack Y id
def item (N i : ℕ) := (N >>> (30*i)) &&& (2^30-1)
def idx (i : ℕ) := 30*i+29
def picked (L : Bucket) := L.foldr (fun i m => (1 <<< idx i) ||| m) 0
def hits (D Y : Bucket) (r : ℕ) :=
  let u := unit Y.length
  let c := (u*r) &&& values Y
  D.foldr (fun z v => hit c u (u*(b-1)) z ||| v) 0
def covers (D Y : Bucket) (r n : ℕ) (L : Bucket) :=
  let whole := unit n*b
  let witness := hits D Y r ||| picked L
  whole &&& witness == whole
variable {α : Type} {s : List α} {f : α → ℕ} {i j r n : ℕ}
variable {D Y L : Bucket}
theorem lane (h : ∀ x ∈ s, f x<base) (hi : i<s.length) (hj : j<30) :
    (pack s f).testBit (30*i+j) = (f s[i]).testBit j := by
  induction s generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [packCons,step (h _ (by simp))]
    cases i with
    | zero => simp [hj]
    | succ i =>
      simp only [List.length_cons] at hi
      rw [if_neg (by omega),show 30*(i+1)+j-30=30*i+j by omega]
      exact ih (by intro z m;exact h z (by simp [m])) (by omega)
theorem entry (s : Wider.Small Y) (hi : i<Y.length) : item (values Y) i = Y[i] := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [item,values,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight]
  have h (x) (mx : x ∈ Y) : id x<base := (s _ mx).trans (by decide)
  by_cases v : j<30
  · rw [lane h hi v,decide_eq_true v,Bool.and_true]
    rfl
  have z := Nat.testBit_lt_two_pow (show Y[i] < 2^j from
     (h _ (List.getElem_mem hi)).trans_le (Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 30≤j)))
  simp [v,z]
theorem wholeBit (h : i<n) : (unit n*b).testBit (idx i) = true := by
  let xs := List.range n
  have len : xs.length=n := List.length_range
  have v := lane (s:=xs) (f:=fun _ => b) (by intro;intro;decide)
    (i:=i) (j:=29) (by omega) (by decide)
  simp only [packUnit,len] at v
  exact v.trans (by decide)
theorem member {x} (t : (picked L).testBit (idx x)) : x ∈ L := by
  induction L with
  | nil => simp [picked] at t
  | cons i rest ih =>
    change ((1 <<< idx i) ||| picked rest).testBit (idx x) = true at t
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at t
    rcases t with h|h
    · rw [List.mem_cons];left;unfold idx at h;omega
    exact List.mem_cons_of_mem _ (ih h)
theorem hitBit (hd : Wider.Small D) (s : Wider.Small Y) (hr : r<b) (hi : i<Y.length) :
    (hits D Y r).testBit (idx i) = true → conflicts D r Y[i] = true := by
  let I := Y.map (fun y => (r,y))
  have v (p) (m : p ∈ I) : A p<b := by
    obtain ⟨j,_,e⟩ := List.mem_map.mp m
    rw [← e]
    exact Nat.and_le_left.trans_lt hr
  have len : I.length=Y.length := List.length_map _
  have eq : (unit Y.length*r) &&& values Y = pack I A := by
    have u := packAnd (I:=Y) (f:=fun _ => r) (g:=id)
      (fun _ _ => hr.trans (by decide)) (fun _ m => (s _ m).trans (by decide))
    rw [packUnit] at u
    exact u.trans (by simp [I,pack,List.map_map,Function.comp_def,A])
  have e := foldHits v hd
  rw [len] at e
  dsimp only [hits]
  rw [eq,e]
  have bit := lane (s:=I) (f:=status D) (fun x _ => lowStatus _ _)
    (i:=i) (j:=29) (by omega) (by decide)
  unfold idx
  rw [bit]
  have eq' : I[i]'(by omega) = (r,Y[i]) := List.getElem_map _
  rw [eq',status]
  split
  · exact fun _ => by assumption
  simp
theorem included (hd : Wider.Small D) (s : Wider.Small Y) (hr : r<b)
    (hi : i<n) (le : n≤Y.length) (test : covers D Y r n L)
    (no : conflicts D r (item (values Y) i) = false) : i ∈ L := by
  have h := congrArg (fun a : ℕ => a.testBit (idx i)) (beq_iff_eq.mp test)
  simp only [Nat.testBit_and,wholeBit hi,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with u|u
  · rw [entry s (hi.trans_le le),hitBit hd s hr (hi.trans_le le) u] at no
    contradiction
  exact member u
end Narrow
