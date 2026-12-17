import Lean

/-!
Split theorems into statement and proof at the boundaries found by Lean's own parser.

`lean --run extract_proofs.lean` reads one JSON request from stdin and writes JSON to stdout.

* `{"headers": {path: source}}` returns the direct imports in each module header.
* `{"module", "source", "options", "targets", "known"}` elaborates the source against `LEAN_PATH`
  with the options that Lake resolved for the module. It returns the prefix, statement and
  completion of every target, with the `known` declarations that each target can already see.
  Concatenating prefix, statement, " :=" and completion gives a prefix of the source. `same_type`
  names the earlier declarations of the module that already prove the statement, and `docstring`
  tells whether the prefix documents the target. Either may give the proof away.

The compiler's declaration ranges connect a qualified name to its syntax. Every statement must also
elaborate to the same type when a placeholder replaces its proof.
-/

open Lean Elab Parser

def orFail (value? : Option α) (message : String) : IO α :=
  value?.getDM (throw <| IO.userError message)

def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw <| IO.userError message

def requireNoErrors (messages : MessageLog) (context : String) : IO Unit := do
  let errors ← (messages.toList.filter (·.severity == .error)).mapM (·.toString)
  require errors.isEmpty s!"{context}:\n{"\n".intercalate errors}"

/-- A command together with the states from which it was parsed and elaborated. -/
structure Step where
  stx : Syntax
  parser : ModuleParserState
  state : Command.State

/-- Parse and elaborate up to the end of the input. `elabCommandTopLevel` clears the message log for
each command and proof bodies report through snapshot tasks, so collect both after every command. -/
partial def runCommands (steps : Array Step) (log : MessageLog) :
    Frontend.FrontendM (Array Step × MessageLog) := do
  let { commandState := state, parserState := parser, .. } ← get
  let scope := state.scopes.head!
  let context : ParserModuleContext := {
    env := state.env
    options := scope.opts
    currNamespace := scope.currNamespace
    openDecls := scope.openDecls }
  let (stx, next, parsed) := parseCommand (← read).inputCtx context parser {}
  let state := { state with snapshotTasks := #[] }
  set ({ commandState := state, parserState := next, cmdPos := parser.pos } : Frontend.State)
  Frontend.elabCommandAtFrontend stx
  let after := (← get).commandState
  let tree := Language.SnapshotTree.mk { diagnostics := .empty } after.snapshotTasks
  let log := tree.getAll.foldl (· ++ ·.diagnostics.msgLog) (log ++ parsed ++ after.messages)
  let steps := steps.push { stx, parser, state }
  if isTerminalCommand stx then return (steps, log) else runCommands steps log

def elaborate (input : InputContext) (parser : ModuleParserState) (state : Command.State) :
    IO (Array Step × MessageLog × Environment) := do
  let ((steps, log), final) ← ((runCommands #[] {}).run { inputCtx := input }).run
    { commandState := state, parserState := parser, cmdPos := parser.pos }
  return (steps, log, final.commandState.env)

/-- Where the compiler recorded the name of a declaration of this module. -/
def namePosition? (env : Environment) (map : FileMap) (name : Name) : Option String.Pos.Raw := do
  guard (env.getModuleIdxFor? name).isNone
  let ranges ← declRangeExt.find? env name
  return map.ofPosition ranges.selectionRange.pos

/-- A declaration node holds its modifiers and then a keyword, name, signature and value.
Mathlib's `lemma` has the same shape as `theorem`. -/
def declares (position : String.Pos.Raw) (stx : Syntax) : Bool :=
  stx[0].isOfKind ``Command.declModifiers && stx[1][1].isOfKind ``Command.declId &&
    stx[1][1].getPos? == some position

def extractTarget (input : InputContext) (steps : Array Step) (env : Environment)
    (known : Array String) (target : String) : IO Json := do
  let name := target.toName
  let source := input.inputString
  let info ← orFail (env.find? name) s!"{target}: no public declaration with this qualified name"
  let position ← orFail (namePosition? env input.fileMap name) s!"{target}: not declared in this module"
  require (info matches .thmInfo _) s!"{target}: not a theorem"
  let (step, decl) ← orFail (steps.findSome? fun step => (step.stx.find? (declares position)).map (step, ·))
    s!"{target}: no theorem syntax at its declaration range"
  let ident := decl[1][1][0].getId.replacePrefix `_root_ .anonymous
  require (ident.isSuffixOf name) s!"{target}: generated from the declaration of {ident}"
  let value := decl[1][3]
  require (value.isOfKind ``Command.declValSimple)
    s!"{target}: equation and `where` proofs have no ` :=` separator and are unsupported"
  -- Documentation stays in the prefix. Attributes and modifiers belong to the statement.
  let start ← orFail (((decl[0].getArgs.extract 1 decl[0].getNumArgs).push decl[1]).findSome? (·.getPos?))
    s!"{target}: missing source position"
  let assign ← orFail value[0].getPos? s!"{target}: missing source position"
  let stop ← orFail value.getTailPos? s!"{target}: missing source position"
  require (step.stx.getTailPos? == some stop)
    s!"{target}: its command continues after the proof, as in a mutual block"
  let space : String.Pos.Raw := ⟨assign.byteIdx - 1⟩
  require (space.get source == ' ') s!"{target}: the proof separator must be written ` :=`"
  let front := String.Pos.Raw.extract source 0 start
  let statement := String.Pos.Raw.extract source start space
  let completion := String.Pos.Raw.extract source ⟨assign.byteIdx + 2⟩ stop
  -- The emitted statement alone must determine the theorem, starting from the same state.
  -- Suppress only the diagnostic for the placeholder inserted in this type probe.
  let probe := { step.state with scopes := step.state.scopes.map fun s =>
    { s with opts := s.opts.setBool `warn.sorry false } }
  let (alone, messages, placeholderEnv) ← elaborate (mkInputContext (front ++ statement ++ " := sorry") input.fileName)
    step.parser probe
  requireNoErrors messages s!"{target}: the statement does not elaborate alone"
  require (alone.size == 2) s!"{target}: the statement spans {alone.size - 1} commands"
  let placeholder ← orFail (placeholderEnv.find? name) s!"{target}: the statement declares another name"
  require (placeholder.type == info.type && placeholder.levelParams == info.levelParams)
    s!"{target}: the statement alone has a different type"
  let visible := known.filter fun other => other != target &&
    ((env.getModuleIdxFor? other.toName).isSome ||
      (namePosition? env input.fileMap other.toName).any (· < start))
  let levels := info.levelParams.map mkLevelParam
  let sameType := env.constants.map₂.toList.filterMap fun (other, earlier) => do
    guard (other != name && !(privateToUserName other).isInternalDetail)
    guard (earlier.levelParams.length == levels.length)
    guard (earlier.type.instantiateLevelParams earlier.levelParams levels == info.type)
    guard ((← namePosition? env input.fileMap other) < start)
    return (privateToUserName other).toString
  return Json.mkObj [("prefix", front), ("statement", statement), ("completion", completion),
    ("visible", toJson visible), ("same_type", toJson (sameType.toArray.qsort (· < ·))),
    ("docstring", (← findDocString? env name).isSome)]

def directImports (path source : String) : IO (Array String) := do
  let (header, _, messages) ← parseHeader (mkInputContext source path)
  requireNoErrors messages s!"{path}: invalid module header"
  return (headerToImports header (includeInit := false)).map (·.module.toString)

def extractModule (request : Json) : IO Json := do
  let get (α) [FromJson α] (key : String) : IO α := IO.ofExcept (request.getObjValAs? α key)
  let module ← get String "module"
  let input := mkInputContext (← get String "source") module
  let options := (← get LeanOptions "options").toOptions
  -- The command-line frontend enables async elaboration unless the project overrides it.
  -- This affects which kernel checks share the proof's heartbeat budget.
  let options := Elab.async.setIfNotSet options true
  let (header, parser, messages) ← parseHeader input
  let (env, messages) ← processHeader header options messages input (mainModule := module.toName)
  requireNoErrors messages s!"{module}: imports failed"
  -- As in Lean's own frontend, imported modules may define the options and their types.
  let options ← Language.Lean.reparseOptions options
  let (steps, messages, env) ← elaborate input parser (Command.mkState env {} options)
  requireNoErrors messages s!"{module}: source does not elaborate"
  let known ← get (Array String) "known"
  let tasks ← (← get (Array String) "targets").mapM fun target =>
    return (target, ← extractTarget input steps env known target)
  return Json.mkObj tasks.toList

unsafe def main : IO UInt32 := do
  -- Imported tactics and syntax extensions register themselves through initializers.
  enableInitializersExecution
  try
    let request ← IO.ofExcept (Json.parse (← (← IO.getStdin).readToEnd))
    let result ← match request.getObjVal? "headers" with
      | .ok files =>
        let files ← IO.ofExcept files.getObj?
        Json.mkObj <$> files.toList.mapM fun (path, source) =>
          return (path, toJson (← directImports path (← IO.ofExcept source.getStr?)))
      | .error _ => extractModule request
    IO.println (json% { lean : $(Lean.versionString), result : $result }).compress
    return 0
  catch error =>
    IO.eprintln error
    return 1
