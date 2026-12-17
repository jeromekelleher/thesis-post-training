import Lean

/-! Print the compiled declarations of the named modules, one JSON line each.

Usage: `lean --run dump_declarations.lean MODULE... [--axioms NAME...]`.
The first line counts the declarations in every Thesis module that was loaded, so a reader can
tell a partial dump from a complete one. Each term is written as its table of distinct subterms.
Equal lines mean equal kernel terms with the same universe levels, binder names and binder
annotations. Two things the kernel ignores are left out because a move alone changes them:
`mdata`, which holds source positions, and the macro scopes of a binder, which name its module.
Values include private bodies and proofs. The declarations named after `--axioms` also list the
axioms they reach. -/

open Lean

structure Table where
  -- `Expr` itself compares up to binder names and annotations.
  index : Std.HashMap ExprStructEq Nat := {}
  known : Std.HashMap String Nat := {}
  rows : Array String := #[]

partial def level : Level → String
  | .zero => "0"
  | .succ u => s!"(s {level u})"
  | .max u v => s!"(m {level u} {level v})"
  | .imax u v => s!"(i {level u} {level v})"
  | .param n => s!"(p {reprStr n})"
  | .mvar n => s!"(? {reprStr n.name})"

partial def visit (e : Expr) : StateM Table Nat := do
  if let .mdata _ x := e then return (← visit x)
  if let some i := (← get).index[ExprStructEq.mk e]? then return i
  let row ← match e with
    | .bvar i => pure s!"b {i}"
    | .fvar i => pure s!"f {reprStr i.name}"
    | .mvar i => pure s!"? {reprStr i.name}"
    | .sort u => pure s!"s {level u}"
    | .const n us => pure s!"c {reprStr n} {us.map level}"
    | .app f a => do pure s!"a {← visit f} {← visit a}"
    | .lam n t b i => do pure s!"l {reprStr n.eraseMacroScopes} {reprStr i} {← visit t} {← visit b}"
    | .forallE n t b i => do pure s!"p {reprStr n.eraseMacroScopes} {reprStr i} {← visit t} {← visit b}"
    | .letE n t v b d => do pure s!"e {reprStr n.eraseMacroScopes} {d} {← visit t} {← visit v} {← visit b}"
    | .lit (.natVal n) => pure s!"n {n}"
    | .lit (.strVal s) => pure s!"t {reprStr s}"
    | .mdata _ x => do pure s!"m {← visit x}" -- handled above
    | .proj n i x => do pure s!"j {reprStr n} {i} {← visit x}"
  modifyGet fun t => match t.known[row]? with
    | some i => (i, { t with index := t.index.insert ⟨e⟩ i })
    | none =>
      let i := t.rows.size
      (i, ⟨t.index.insert ⟨e⟩ i, t.known.insert row i, t.rows.push row⟩)

def term (e : Expr) : String :=
  -- The root is always the last row, because no term equals one of its own subterms.
  "\n".intercalate ((visit e).run {}).2.rows.toList

def hints : ReducibilityHints → String
  | .opaque => "opaque"
  | .abbrev => "abbrev"
  | .regular height => s!"regular {height}"

def describe : ConstantInfo → String × String
  | .thmInfo v => ("theorem", term v.value)
  | .defnInfo v => (s!"def {reprStr v.safety} {hints v.hints}", term v.value)
  | .opaqueInfo v => (s!"opaque {v.isUnsafe}", term v.value)
  | .axiomInfo v => (s!"axiom {v.isUnsafe}", "")
  | .quotInfo _ => ("quot", "")
  | .inductInfo v => (s!"inductive {v.numParams} {v.numIndices} {v.ctors.map reprStr} \
      {v.numNested} {v.isRec} {v.isUnsafe} {v.isReflexive}", "")
  | .ctorInfo v => (s!"constructor {reprStr v.induct} {v.cidx} {v.numParams} {v.numFields}", "")
  | .recInfo v => (s!"recursor {v.numParams} {v.numIndices} {v.numMotives} {v.numMinors} {v.k}",
      "\n\n".intercalate (v.rules.map fun r => s!"{reprStr r.ctor} {r.nfields}\n{term r.rhs}"))

/-- Collect the axioms reachable from a constant through types, bodies, proofs and constructors.
This walks the terms themselves and does not read the axiom lists cached in compiled modules. -/
def axiomsOf (env : Environment) (root : Name) : IO (Array Name) := do
  let mut seen : Std.HashSet Name := {}
  let mut pending : Array Name := #[root]
  let mut found : Array Name := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throw (IO.userError s!"missing constant {name}")
    if let .axiomInfo _ := info then found := found.push name
    if let .inductInfo v := info then pending := pending ++ v.ctors.toArray
    pending := pending ++ info.type.getUsedConstants
    -- Without `allowOpaque`, `value?` would skip the proofs of theorems.
    if let some value := info.value? (allowOpaque := true) then
      pending := pending ++ value.getUsedConstants
  return found

def main (args : List String) : IO Unit := do
  let (modules, rest) := args.span (· != "--axioms")
  let modules := modules.map String.toName
  let audited := (rest.drop 1).map String.toName
  initSearchPath (← findSysroot)
  let env ← importModules (modules.toArray.map fun m => { module := m }) {}
  let out ← IO.getStdout
  let mut loaded : List (String × Json) := []
  for m in env.allImportedModuleNames, data in env.header.moduleData do
    if m.getRoot == `Thesis then
      loaded := (toString m, toJson data.constNames.size) :: loaded
  out.putStrLn (Json.mkObj [("modules", Json.mkObj loaded)]).compress
  for m in modules do
    let some idx := env.getModuleIdx? m | throw (IO.userError s!"module {m} was not loaded")
    let data := env.header.moduleData[idx.toNat]!
    unless data.constants.size == data.constNames.size do throw (IO.userError s!"incomplete module {m}")
    for name in data.constNames, info in data.constants do
      unless info.name == name do throw (IO.userError s!"misaligned constant {name} in {m}")
      let (kind, value) := describe info
      let mut row := [("module", toJson (toString m)), ("name", toJson (toString name)),
        ("kind", toJson kind), ("levels", toJson (info.levelParams.map toString)),
        ("type", toJson (term info.type)), ("value", toJson value)]
      if audited.contains name then
        let found ← axiomsOf env name
        row := ("axioms", toJson (found.map toString)) :: row
      out.putStrLn (Json.mkObj row).compress
