import Lean.CoreM
import Lean.Replay

/-!
# Sequential kernel replay of the two supplements

Given their module lists, read the already checked local object files
from LEAN_PATH. Start with just the external imports. Feed each local
module's declarations to Lean's kernel replay in dependency order.
No compilation or project build occurs in this program.
-/

open Lean

/-- Read a module list in the format distributed with each supplement.
Keep the first occurrence when the two lists share a prerequisite. -/
def readOrder (lists : List String) : IO (Array Name) := do
  let mut order := #[]
  for path in lists do
    let lines := (← IO.FS.readFile path).splitOn "\n"
    for line in lines do
      unless line.isEmpty do
        let mod := (line.replace "/" ".").toName
        unless (`Proofs.NumberTheory).isPrefixOf mod do
          throw <| IO.userError s!"Unexpected module {mod} in {path}"
        unless order.contains mod do order := order.push mod
  if order.isEmpty then throw <| IO.userError "No local modules to check"
  return order

/-- Use the same kernel replay primitive as LeanChecker. The proof files
here have ordinary imports, so each object is a single complete part.
Reject a split file instead of checking just its exported declarations.
The starting environment must contain no local proof module. -/
def main (lists : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let order ← readOrder lists
  let mut external : Array Import := #[]
  let mut data : Array (Name × ModuleData) := #[]
  let mut seen : NameSet := {}
  for mod in order do
    let file ← findOLean mod
    if ← (OLeanLevel.private.adjustFileName file).pathExists then
      throw <| IO.userError s!"Expected a single-part object for {mod}"
    let parts ← readModuleDataParts #[file]
    let some (info, _) := parts[0]? | throw <| IO.userError s!"Cannot read {file}"
    for dep in info.imports do
      if (`Proofs).isPrefixOf dep.module then
        unless seen.contains dep.module do
          throw <| IO.userError s!"Missing prior import {dep.module} for {mod}"
      else
        unless external.any (fun m => m.module == dep.module) do
          external := external.push dep
    data := data.push (mod,info)
    seen := seen.insert mod
  let base ← importModules external {} 0
  if base.header.moduleNames.any (fun m => (`Proofs).isPrefixOf m) then
    throw <| IO.userError "A local module occurred in the external imports"
  let mut env := base.toKernelEnv
  let mut count := 0
  for (mod, info) in data do
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for ci in info.constants do
      if ci.isAxiom then throw <| IO.userError s!"Unexpected axiom {ci.name} in {mod}"
      if !ci.isUnsafe && !ci.isPartial then
        decls := decls.insert ci.name ci
    env ← env.replay decls
    count := count + decls.size
    IO.println s!"{mod} {decls.size}"
    (← IO.getStdout).flush
  IO.println s!"Kernel replay complete for {data.size} local modules and {count} declaration entries."
