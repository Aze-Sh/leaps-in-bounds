import Lean
import Lean.Replay

open Lean
namespace CheckBound

def api := `LeapsInBounds.Statements.Zarankiewicz
def upper := `LeapsInBounds.Zarankiewicz.UpperBound
def base : Array Name := #[
  api,
  `Mathlib.Algebra.BigOperators.Fin,
  `Mathlib.Algebra.Order.BigOperators.Group.Finset,
  `Mathlib.Data.Finset.Powerset,
  `Mathlib.Data.Nat.Choose.Basic,
  `Mathlib.LinearAlgebra.Dimension.Constructions,
  `Mathlib.LinearAlgebra.Dimension.Finite,
  `Mathlib.LinearAlgebra.FiniteDimensional.Lemmas,
  `Mathlib.Tactic.FinCases,
  `Mathlib.Tactic.IntervalCases,
  `Mathlib.Tactic.Linarith,
  `Mathlib.Tactic.NormNum,
  `Mathlib.Tactic.Ring]

def statements : IO Environment := do
  let env ← importModules (base.map fun m => {module := m}) {}
  unless env.getModuleIdxFor? upper == env.getModuleIdx? api && (env.getModuleIdx? api).isSome do
    throw (IO.userError "The Zarankiewicz statement is missing from the trusted module")
  return env

def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def axiomCheck (env : Environment) (thm : Name) : IO Unit := do
  let mut todo := [thm]
  let mut seen : NameSet := {}
  let mut found : List Name := []
  while !todo.isEmpty do
    let x :: rest := todo | break
    todo := rest
    if seen.contains x then continue
    seen := seen.insert x
    let some ci := env.toKernelEnv.find? x | throw (IO.userError s!"Missing dependency {x}")
    match ci with
    | .axiomInfo _ =>
      unless x ∈ permitted do throw (IO.userError s!"Unapproved axiom {x}")
      found := x :: found
    | _ => pure ()
    for n in ci.getUsedConstantsAsSet do
      if !seen.contains n then todo := n :: todo
  IO.println s!"Checked dependencies of {thm}. Axioms {found}"

def compare (env : Environment) (n k : Nat) (thm : Name) : IO Unit := do
  let some (.thmInfo v) := env.toKernelEnv.find? thm | throw (IO.userError s!"Missing theorem {thm}")
  unless v.levelParams.isEmpty do throw (IO.userError "Unexpected universe parameter")
  let target := mkApp3 (mkConst upper) (mkNatLit n) (mkNatLit 3) (mkNatLit k)
  unless Kernel.isDefEqGuarded env {} v.type target do
    throw (IO.userError s!"Kernel type comparison failed for {thm} against {upper} {n} 3 {k}")
  IO.println s!"Kernel comparison passed for {upper} {n} 3 {k}"
  axiomCheck env thm

def fromData (env : Environment) (m : Name) : IO Environment := do
  let path ← findOLean m
  let parts ← readModuleDataParts #[path]
  let some (data, _) := parts[0]? | throw (IO.userError s!"Empty module {m}")
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    if c.isAxiom then throw (IO.userError s!"Unexpected project axiom in {m}")
    cs := cs.insert c.name c
  let out ← env.replay cs
  for c in data.constants do
    if !c.isUnsafe && !c.isPartial && (out.toKernelEnv.find? c.name).isNone then
      throw (IO.userError s!"Replayed declaration not found: {c.name}")
  return out

def run (n k : Nat) (thm : Name) (path : String) (quick : Bool) : IO Unit := do
  let names := ((← IO.FS.readFile path).splitOn "\n").map (fun s => s.trimAscii.toString.toName)
  let modules := names.filter (!·.isAnonymous)
  let some target := modules.getLast? | throw (IO.userError "Empty module list")
  if quick then
    let env ← importModules #[{module:=api},{module:=target}] {}
    unless env.getModuleIdxFor? upper == env.getModuleIdx? api &&
        env.getModuleIdxFor? thm == env.getModuleIdx? target do
      throw (IO.userError "Unexpected theorem or statement origin")
    compare env n k thm
    IO.println "Direct type and dependency check only"
    return
  let mut env ← statements
  if (env.toKernelEnv.find? thm).isSome then throw (IO.userError "The theorem was already in the base")
  let out ← IO.getStdout
  for m in modules, i in [:modules.length] do
    if m == target && (env.toKernelEnv.find? thm).isSome then
      throw (IO.userError "The theorem is not in the last module")
    let a ← IO.monoMsNow
    env ← fromData env m
    IO.println s!"[{i+1}/{modules.length}] {m} {(← IO.monoMsNow)-a} ms"
    out.flush
  compare env n k thm
  IO.println s!"Replayed {modules.length} modules. PASS"

end CheckBound

def main (args : List String) : IO Unit := do
  let n :: k :: key :: path :: flags := args | throw (IO.userError "usage: n k theorem modules.txt [quick]")
  unless flags.isEmpty || flags == ["quick"] do throw (IO.userError "Invalid arguments")
  let some n := n.toNat? | throw (IO.userError "Invalid matrix order")
  let some k := k.toNat? | throw (IO.userError "Invalid bound")
  initSearchPath (← findSysroot)
  CheckBound.run n k key.toName path (!flags.isEmpty)
