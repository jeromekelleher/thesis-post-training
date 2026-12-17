-- A plain import exposes theorem bodies to the transitive axiom collector.
import Lean
import Thesis

open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let sources ← (System.FilePath.mk "Thesis").walkDir
  for path in sources do
    if path.extension == some "lean" then
      let moduleName := String.toName (String.intercalate "." (path.withExtension "").components)
      unless env.header.moduleNames.contains moduleName do
        throwError "missing module {moduleName} for {path}"
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    unless `Thesis |>.isPrefixOf env.header.moduleNames[index.toNat]! do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "disallowed axiom {ax} in {name}"
    checked := checked + 1
  if checked == 0 then throwError "no thesis declarations loaded"
  logInfo m!"Audited {checked} thesis declarations, including generated declarations."
