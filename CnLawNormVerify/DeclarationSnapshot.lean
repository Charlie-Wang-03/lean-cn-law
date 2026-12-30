import Lean

/-! Offline execution analysis. Import only freshly built, trusted project modules.
    Keep proof edges separate from the review tool's proposition-only graph. -/
open Lean

-- Intern both shared kernel expressions and their normalized forms. Expanding a
-- shared proof as a tree can be exponential. Indices are local to one expression.
private structure Table where
  seen : Std.HashMap ExprStructEq Nat := {}
  ids : Std.HashMap String Nat := {}
  entries : Array String := #[]

private def encode (params : List Name) (e : Expr) : Array String := Id.run do
  let rec visit (x : Expr) : StateM Table Nat := do
    if let some i := (← getThe Table).seen[ExprStructEq.mk x]? then return i
    let row : Json ← match x with
    | .bvar i => pure <| Json.arr #["bound", toJson i]
    | .sort u => pure <| Json.arr #["sort", toJson (reprStr u)]
    | .const n us => pure <| Json.arr #["const", toJson n.toString, toJson (us.map reprStr)]
    | .app f a => pure <| Json.arr #["app", toJson (← visit f), toJson (← visit a)]
    | .lam _ t b bi =>
      pure <| Json.arr #["lam", toJson bi.toUInt64, toJson (← visit t), toJson (← visit b)]
    | .forallE _ t b bi =>
      pure <| Json.arr #["all", toJson bi.toUInt64, toJson (← visit t), toJson (← visit b)]
    | .letE _ t v b nd =>
      pure <| Json.arr #["let", toJson nd, toJson (← visit t), toJson (← visit v),
        toJson (← visit b)]
    | .lit (.natVal n) => pure <| Json.arr #["nat", toJson n]
    | .lit (.strVal s) => pure <| Json.arr #["str", toJson s]
    | .proj n i b =>
      pure <| Json.arr #["proj", toJson n.toString, toJson i, toJson (← visit b)]
    | .mdata _ b => return ← visit b
    | .fvar _ | .mvar _ => panic! "expected a closed kernel expression"
    let key := row.compress
    let s ← getThe Table
    let i := s.ids.getD key s.entries.size
    let entries := if i == s.entries.size then s.entries.push key else s.entries
    set ({ seen := s.seen.insert ⟨x⟩ i, ids := s.ids.insert key i, entries } : Table)
    return i
  let levels := params.zipIdx.map fun (_, i) => .param (.num .anonymous i)
  let (_, s) := (visit (e.instantiateLevelParams params levels)).run {}
  return s.entries

private def owner (env : Environment) (n : Name) : IO Name := do
  let some i := env.getModuleIdxFor? n
    | throw <| IO.userError s!"unresolved declaration: {n}"
  return env.header.moduleNames[i.toNat]!

private def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "assumption"
  | .quotInfo _ => "quotient"

-- The independent audit imports several extractors together. Only the
-- one-shot stdin driver in declaration_impact.py defines a root-level main.
def CnLawAudit.declarationSnapshot (modules : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := modules.toArray.map String.toName
  let env ← importModules (names.map fun n => ({module := n} : Import)) {}
  let mut todo := #[]
  for n in names do
    let some i := env.getModuleIdx? n | throw <| IO.userError s!"missing module: {n}"
    todo := todo ++ env.header.moduleData[i.toNat]!.constNames
  let mut seen : NameSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"missing declaration: {n}"
    let moduleName ← owner env n
    let project := fun m => (`CnLaw).isPrefixOf m || names.contains m
    if !project moduleName then continue
    let ctors := match ci with
      | .inductInfo info => info.ctors.toArray
      | _ => #[]
    let value := ci.value? (allowOpaque := true)
    let mut edges := #[]
    for (label, refs) in [("type", ci.type.getUsedConstants ++ ctors),
        (if ci.isTheorem then "proof" else "definition",
          value.map Expr.getUsedConstants |>.getD #[])] do
      for dep in refs do
        if project (← owner env dep) then
          edges := edges.push (label, dep.toString)
          todo := todo.push dep
    let signature := (ci.levelParams.length, ctors.map Name.toString, encode ci.levelParams ci.type)
    IO.println <| (Json.mkObj [
      ("name", toJson n.toString), ("module", toJson moduleName.toString),
      ("kind", toJson (kind ci)), ("private", toJson (isPrivateName n)),
      ("type", toJson signature), ("body", toJson (value.map (encode ci.levelParams))),
      ("edges", toJson edges)]).compress
