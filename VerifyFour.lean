import Lean

/-!
Run `lean -o Reference.olean Reference.lean` and then
`lean -j2 -s65536 --run VerifyFour.lean` with both modules on LEAN_PATH.
The two imports are separate. Neither environment is the kernel replay base.
-/

open Lean

private def targets : List Name :=
  [`four_percent, `four_explicit, `four_radical, `four_one_sided, `separates_four, `erdos_woods_via_four]

/-- Collect types and bodies, including opaque proofs and mutual inductive blocks.
Lean's replay skips partial and unsafe declarations, so reject them here. -/
private def closure (proof reference : Environment) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut pending := targets.map (`ErdosWoods ++ ·)
  let mut all : Std.HashMap Name ConstantInfo := {}
  while !pending.isEmpty do
    let n :: rest := pending | throw <| IO.userError "Empty stack"
    pending := rest
    if all.contains n then continue
    let some c := proof.find? n | throw <| IO.userError s!"Missing dependency {n}"
    if c.name != n || c.isPartial || c.isUnsafe then
      throw <| IO.userError s!"Invalid, unsafe or partial dependency {n}"
    -- A source-level partial definition has an opaque logical placeholder.
    if let .opaqueInfo _ := c then
      if (proof.find? (Compiler.mkUnsafeRecName n)).any (·.isPartial) then
        throw <| IO.userError s!"Partial implementation of {n}"
    if let .axiomInfo a := c then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      let some (.axiomInfo orig) := reference.find? n
        | throw <| IO.userError s!"Missing standard axiom {n}"
      unless a == orig do throw <| IO.userError s!"Altered standard axiom {n}"
      IO.println s!"Checked standard axiom {n}"
    -- Shared primitives such as Nat.primeFactors must retain their definitions.
    if let some base := reference.find? n then
      unless base.toConstantVal == c.toConstantVal && base.value? == c.value? do
        throw <| IO.userError s!"Changed reference declaration {n}"
    all := all.insert n c
    if let .inductInfo v := c then pending := v.all ++ pending
    for dep in c.getUsedConstantsAsSet do
      unless all.contains dep do pending := dep :: pending
  return all

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let reference ← importModules #[{module := `Reference}] {}
  let proof ← importModules #[{module := `FourBound}] {}
  let all ← closure proof reference
  IO.println s!"Replaying {all.size} declarations from an empty kernel."
  (← IO.getStdout).flush
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay all
  for (n, c) in all do
    let some v := checked.find? n | throw <| IO.userError s!"Failed to replay {n}"
    unless v.toConstantVal == c.toConstantVal do
      throw <| IO.userError s!"Replayed type mismatch for {n}"
  -- Ask the kernel to accept each theorem *at the independent type* without
  -- adding any definitions from Reference. This unfolds the project's aliases.
  for t in targets do
    let n := `ErdosWoods ++ t
    let some (.thmInfo h) := checked.find? n | throw <| IO.userError s!"Expected theorem {n}"
    let some (.defnInfo r) := reference.find? (`FourReference ++ t)
      | throw <| IO.userError s!"Missing reference statement for {n}"
    unless h.levelParams.isEmpty && r.levelParams.isEmpty && r.type == mkSort .zero do
      throw <| IO.userError s!"Unexpected parameters or reference type for {n}"
    let test := Declaration.thmDecl {
      name := `FourChecked ++ t, levelParams := [], type := r.value, value := mkConst n }
    unless (checked.addDeclCore 0 0 test none).isOk do
      throw <| IO.userError s!"Reference type mismatch for {n}"
    IO.println s!"Kernel verified {n} at its independent type."
