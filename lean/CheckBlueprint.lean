import Lean
import Thesis

/-! Print one JSON line for every constant in a Thesis module: its kind, the line of its name in the
source, the axioms it uses, and the Thesis constants its meaning refers to. A theorem's meaning is
its type. A definition's meaning also includes its body. `tools/audit_blueprint.py` reads the
output. -/

open Lean

/-- The constants that fix what a declaration says, leaving out theorem proofs. -/
def meaning (info : ConstantInfo) : Array Name :=
  match info with
  | .defnInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .opaqueInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .inductInfo d => d.type.getUsedConstants ++ d.ctors.toArray
  | .ctorInfo d => d.type.getUsedConstants.push d.induct
  | .recInfo d => d.type.getUsedConstants ++ d.all.toArray
  | other => other.type.getUsedConstants

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let thesisModule? (name : Name) : Option Name := do
    let index ← env.getModuleIdxFor? name
    let moduleName := env.header.moduleNames[index.toNat]!
    guard (`Thesis |>.isPrefixOf moduleName)
    return moduleName
  let mut lines : Array String := #[]
  for (name, info) in env.constants.toList do
    let some moduleName := thesisModule? name | continue
    let used := (meaning info).filter fun n => n != name && (thesisModule? n).isSome
    let used := used.toList.eraseDups.map fun n => Json.str n.toString
    let axioms := (← collectAxioms name).toList.map fun n => Json.str n.toString
    let line := (← findDeclarationRanges? name).map (·.selectionRange.pos.line)
    lines := lines.push <| Json.compress <| Json.mkObj [
      ("name", name.toString), ("line", toJson line), ("module", moduleName.toString), ("kind", kindOf info),
      ("private", isPrivateName name), ("axioms", Json.arr axioms.toArray), ("uses", Json.arr used.toArray)]
  if lines.isEmpty then throwError "no thesis constants loaded"
  IO.println (String.intercalate "\n" lines.toList)
