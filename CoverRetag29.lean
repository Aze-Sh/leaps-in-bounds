import CoverVault29
namespace Cov29
def digit (p i : Nat) := (p >>> (4*i)) &&& 15
def permutation (p q : Nat) :=
  (List.range 11).all fun i => decide (digit p i<11) && (digit q (digit p i) == i)
def reorder (L a : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => (reorder L a n) |||
     (extract L (((a >>> (5*n)) &&& 31) % 28) <<< (12*n))
def pick (w i : Nat) := (w >>> i) &&& (((1 <<< 336)-1)/4095)
def retag (L target p q a : Nat) :=
  permutation p q && (List.range 11).all fun i =>
    pick target i == pick (reorder L a 28) (digit p i)
end Cov29
