import Init
namespace Mark28
def extract (w j : Nat) := (w >>> (12*j)) &&& 4095
def tile (w : Nat) := (List.range 27).map (extract w)
def digit (p i : Nat) := (p >>> (4*i)) &&& 15
def permutation (p q : Nat) :=
  (List.range 12).all fun i => decide (digit p i<12) && (digit q (digit p i) == i)
def reorder (L a : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => (reorder L a n) |||
     (extract L (((a >>> (5*n)) &&& 31) % 27) <<< (12*n))
def pick (w i : Nat) := (w >>> i) &&& (((1 <<< 324)-1)/4095)
def retag (L target p q a : Nat) :=
  permutation p q && (List.range 12).all fun i =>
    pick target i == pick (reorder L a 27) (digit p i)
end Mark28
