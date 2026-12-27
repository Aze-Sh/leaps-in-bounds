import Init
namespace Cov29
abbrev Vault := Nat → Nat
def page (w : Nat) : Vault := fun _ => w
def merge (L R : Vault) : Vault := fun i =>
  if (i &&& 1)==0 then L (i >>> 1) else R (i >>> 1)
def extract (w j : Nat) := (w >>> (12*j)) &&& 4095
def tile (w : Nat) := (List.range 28).map (extract w)
def contents (db : Vault) := (List.range 4096).map fun i => tile (db i)
end Cov29
