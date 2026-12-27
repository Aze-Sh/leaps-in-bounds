import ZBStripe
open Finset Wider
open F5 (Bucket Bins pop)
open G30 (conflicts)
namespace Narrow
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {i n : ℕ} {Y L : Bucket} {G : Bins}

def mark1 (L : Bucket) := L.foldr (fun x m => (1 <<< (30*x)) ||| m) 0
def votes (G : Bins) := G.foldr (fun L m => mark1 L + m) 0
def need (v : ℕ) := pop v 29-11
def high (Y : Bucket) := pack Y (fun v => b-need v)
def seen (i : ℕ) (L : Bucket) := if i ∈ L then 1 else 0
def gain (G : Bins) (i : ℕ) := (G.filter fun L => decide (i ∈ L)).length

theorem singleLane (h : i<n) : pack (List.range n) (fun j => if i=j then 1 else 0) = 1 <<< (30*i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,packAppend,List.length_range,packCons]
    have em (f : ℕ → ℕ) : pack [] f=0 := rfl
    rw [em,Nat.zero_mul,Nat.add_zero]
    by_cases e : i=n
    · subst i
      have z := packCongr (I:=List.range n) (f:=fun j => if n=j then 1 else 0) (g:=fun _ => 0) (by
        intro j m
        simp [ne_of_gt (List.mem_range.mp m)])
      rw [z,packUnit,if_pos rfl,Nat.mul_zero,Nat.zero_add,Nat.one_mul,Nat.one_shiftLeft]
    rw [if_neg e,ih (by omega),Nat.zero_mul,Nat.add_zero]

theorem markEq (h : ∀ i ∈ L, i<n) : mark1 L = pack (List.range n) (fun i => seen i L) := by
  induction L with
  | nil => simp [mark1,seen,packUnit]
  | cons a l ih =>
    unfold mark1
    rw [List.foldr_cons,← singleLane (h _ (by simp)),show List.foldr _ _ l=mark1 l from rfl]
    rw [ih (fun i m => h i (by simp [m]))]
    rw [packOr (by intro i _;split <;> decide) (by intro i _;unfold seen;split <;> decide)]
    apply packCongr
    intro i _
    by_cases e : a=i
    · subst a; by_cases k : i∈l <;> simp [seen,k]
    by_cases k : i∈l <;> simp [seen,e,Ne.symm e,k]

theorem votesEq (h : ∀ L ∈ G, ∀ i ∈ L, i<n) :
    votes G = pack (List.range n) (gain G) := by
  induction G with
  | nil => rw [show gain []=(fun _ => 0) from rfl,packUnit];simp [votes]
  | cons a l ih =>
    change mark1 a + votes l = _
    rw [markEq (h _ (by simp)),ih (fun g m => h _ (by simp [m])),packPlus]
    apply packCongr
    intro j _
    by_cases e : j∈a <;> simp [gain,seen,e,add_comm]

theorem highEq (Y : Bucket) :
    high Y = pack (List.range Y.length) (fun i => b-need (Y.getD i 0)) := by
  unfold high pack
  congr 1
  apply List.ext_getElem
  · simp
  intro j hj ht
  have h : j<Y.length := by simpa using hj
  rw [List.getElem_map,List.getElem_map,List.getElem_range,F5.getEq h]

theorem popSmall (v : ℕ) : need v ≤ 29 := by
  have a : (G30.mask v).card≤29 := (card_le_card (filter_subset _ _)).trans (card_range 29).le
  rw [need,G30.popMask]
  omega
theorem bitHigh {v} (h : v<base) : v.testBit 29 = true → b≤v := by
  intro t
  by_contra! e
  have u := Nat.testBit_lt_two_pow (i:=29) (show v < 2^29 from e)
  simp [u] at t
theorem gainOK (e : ∀ L ∈ G, ∀ j ∈ L, j<Y.length) (cap : G.length < b) (hi : i<Y.length)
    (c : (votes G + high Y).testBit (idx i)) : need Y[i] ≤ gain G i := by
  have sm (j) (_ : j ∈ List.range Y.length) : gain G j+(b-need (Y.getD j 0)) < base := by
    have t : gain G j≤G.length := List.length_filter_le _ _
    unfold b base at *
    omega
  rw [votesEq e,highEq,packPlus,idx,lane sm (by simp [hi]) (by decide)] at c
  simp only [List.getElem_range,F5.getEq hi] at c
  have g := sm i (List.mem_range.mpr hi)
  rw [F5.getEq hi] at g
  have z := bitHigh g c
  have := popSmall (Y[i])
  unfold b at *
  omega
end Narrow
