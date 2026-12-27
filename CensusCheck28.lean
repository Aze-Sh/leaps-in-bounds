import RetagAPI28
import LinkEvaluator

namespace Mark28
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
abbrev Vault := Nat → Nat
def page (w : Nat) : Vault := fun _ => w
def merge (L R : Vault) : Vault := fun i =>
  if (i &&& 1)==0 then L (i >>> 1) else R (i >>> 1)

def extend (L x : Nat) := x + (L <<< 12)
def stepPool (L : List Nat) (k : Nat) :=
  LinkFast.del (LinkFast.del (LinkFast.high k) (LinkFast.high (k+1)))
    (L.foldr (fun z a => LinkFast.block z ||| a) 0)

def triples (L : List Nat) (t : Bool) := if t then stepPool L 3 else 0
def after3 (t : Bool) (b v : Nat) := if t then LinkFast.yes b v else 0
def count3 (t : Bool) := if t then 1 else 0

def startOK (L : List Nat) (k : Nat) (t : Bool) (x : Nat) :=
  decide (k+count3 t≤27) &&
  (List.range (27-(k+count3 t))).all (fun j => L.contains (extract x j)) &&
  L.all (fun y => decide (4≤LinkFast.pop y 12 ∧ (k=0 ∨ 5≤LinkFast.pop y 12)))

def prove (db : Vault) : Nat → Nat → Bool → Nat → Nat → Nat → Nat → Bool
 | 0, _,_,_,_,_,_ => false
 | d+1, k,t,L,a,b,w =>
    let v := w &&& 4095
    if v==0 then
      if k==0 then t && (b==0) else a &&& LinkFast.coating (k-1) (w >>> 12) == a
    else if v==1 then
      (k==0) && (!t) && retag L (db ((w >>> 12) &&& 65535))
        ((w >>> 28) &&& 281474976710655)
        ((w >>> 76) &&& 281474976710655) (w >>> 124)
    else if k==0 then
      t && prove db d 0 false (extend L v) a 0 (LinkFast.left w) &&
        prove db d 0 true L a (LinkFast.no b v) (LinkFast.right w)
    else
      prove db d (k-1) t (extend L v) (LinkFast.yes a v) (after3 t b v) (LinkFast.left w) &&
        prove db d k t L (LinkFast.no a v) b (LinkFast.right w)

/-- Auxiliary proof chunks permit a large search to be replayed in small files. -/
inductive Routed (db : Vault) : Nat → Bool → Nat → Nat → Nat → Prop where
 | test {k t L a b d w} (h : prove db d k t L a b w = true) : Routed db k t L a b
 | four {k t L a b v} (small : v < 4096)
    (inc : Routed db k t (extend L v) (LinkFast.yes a v) (after3 t b v))
    (exc : Routed db (k+1) t L (LinkFast.no a v) b) :
    Routed db (k+1) t L a b

theorem splice {db k t L a b v y an bn ao}
    (ok : v<4096 ∧ extend L v=y ∧ LinkFast.yes a v=an ∧
      after3 t b v=bn ∧ LinkFast.no a v=ao)
    (inc : Routed db k t y an bn) (exc : Routed db (k+1) t L ao b) :
    Routed db (k+1) t L a b := by
  obtain ⟨sm,rfl,rfl,rfl,rfl⟩ := ok
  exact Routed.four sm inc exc

def Done (db : Vault) (s : List Nat) (k : Nat) (t : Bool) :=
   ∃ L, startOK s k t L=true ∧ Routed db k t L (stepPool s 4) (triples s t)

theorem closePage {db s k t L a b}
    (ok : startOK s k t L=true ∧ stepPool s 4=a ∧ triples s t=b)
    (h : Routed db k t L a b) : Done db s k t := by
  exact ⟨L,ok.1,by rw [ok.2.1,ok.2.2]; exact h⟩
end Mark28
