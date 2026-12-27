import OT329
namespace M329

/-- Every partial decision remembers its selected columns, the excluded
    indices and the amounts still needed above the two baselines. -/
structure Query where
  used : List Nat
  upper : Nat
  lower : Nat
  target : Nat
  total : Nat

def first (p : Instance) : Query := ⟨names p.D,0,0,4,22⟩

def takeCol (p : Instance) (n m : Nat) (s : Query) (j : Nat) : Query :=
  let x := I11.pix p.high j
  ⟨x::s.used, s.upper ||| I11.active s.used n p.high x,
   s.lower ||| I11.active s.used m p.both x, s.target-(stable x-11),s.total-(stable x-10)⟩

def skipCol (s : Query) (j : Nat) : Query :=
  ⟨s.used,cutout s.upper j,s.lower,s.target,s.total⟩

def evaluate (p : Instance) (n m : Nat) (s : Query) (d w : Nat) : Bool :=
  search p n m d s.used s.upper s.lower s.target s.total w

inductive Closed (p : Instance) (n m : Nat) : Query → Prop where
  | checked {s : Query} (d w : Nat) (ok : evaluate p n m s d w = true) : Closed p n m s
  | split {s : Query} (j : Nat) (left : Closed p n m (takeCol p n m s j))
      (right : Closed p n m (skipCol s j)) : Closed p n m s

def Finished (p : Instance) (n m : Nat) :=
  witness n p.high = true ∧ witness m p.both = true ∧ Closed p n m (first p)

end M329
