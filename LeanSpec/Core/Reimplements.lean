import Lean

/-! `@[reimplements ORIGINAL "reason"]`: a definition that computes the same function as
`ORIGINAL` says so. Reuse is the rule (`LeanSpec/Spec/Reuse.lean`); a copy is allowed
when the original cannot serve, and then it is declared, never silent. Two reasons are
known: the kernel cannot unfold the original (a `decide +kernel` proof needs a `List`
form of a `String` function), or the original is behind an import firewall.

`ORIGINAL` is resolved when it is in scope and kept as written when it is not, since a
copy across a firewall cannot see what it copies. For a declaration from another
package, apply it afterwards: `attribute [reimplements String.splitOn "..."] f`.

The library reads the declarations with `reimplementations`; lean-spec's tests require
evidence that each copy agrees with its original. -/

namespace LeanSpec.Core
open Lean

/-- A declared copy: `decl` computes what `original` computes, for `reason`. -/
structure Reimplementation where
  decl : Name
  original : Name
  reason : String
  deriving Inhabited, Repr, BEq

initialize reimplementationsExt :
    SimplePersistentEnvExtension Reimplementation (Array Reimplementation) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[] }

syntax (name := reimplementsAttr) "reimplements " ident str : attr

initialize registerBuiltinAttribute {
  name := `reimplementsAttr
  descr := "declares that a definition reimplements another, and why"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do
      throwError "@[reimplements] is global: a copy is declared for every importer"
    match stx with
    | `(attr| reimplements $o:ident $r:str) =>
      let reason := r.getString
      if reason.trimAscii.isEmpty then
        throwError "@[reimplements] on {decl}: give the reason the original cannot serve"
      let resolved := (← resolveGlobalName o.getId).filter (·.2.isEmpty)
      let original := (resolved.head?.map (·.1)).getD o.getId
      if original == decl then
        throwError "@[reimplements] on {decl}: a declaration does not reimplement itself"
      modifyEnv (reimplementationsExt.addEntry · { decl, original, reason })
    | _ => Elab.throwUnsupportedSyntax }

/-- Every declared copy in the environment, imported ones included. -/
def reimplementations (env : Environment) : Array Reimplementation :=
  reimplementationsExt.getState env

end LeanSpec.Core
