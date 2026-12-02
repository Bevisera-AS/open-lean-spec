import LeanSpec.Logic.Core

/-!
# Reuse: no duplicates, no reinvention, as a spec of the code base

A change to how lean-spec, and the code an agent writes with it, is kept: one job, one
definition; what the standard library or a reachable package already has is reused;
a copy that must exist (a kernel-reducible form, or a helper behind an import firewall)
says what it copies and shows that it agrees.

`Sig` is the helpers of the lean-spec family that the review of 2026-11-27 found, where
each lives, and what is known of them; the review read the code, and the duplicate check
added in apply found the rest. The requirements say what the goal asks of them. `today`
is the tree before apply and a counter-model: five rows refute it. `purist` is the wrong
fix that deletes every reimplementation. `applied` is the tree after apply.

Phase: applied. The product is the source tree, not a Lean value, so the bar is
`evidenced` and every row stays `model`: `applied` is written by hand from the tree. Two
rows are also checked on the tree itself, in `lake test`: `#no_identical_bodies`
(`noIdenticalBodies`) and `#reimplementations_agree` (`copiesDeclared`), both in
`LeanSpec/Tests/Reuse.lean`.
-/

namespace LeanSpec.Spec.Reuse

open LeanSpec.Logic

spec_bar evidenced

/-- Where a helper lives. `core` is lean-spec's Core and Logic (not the module system, so
no `module` file can import it); `process` is `LeanSpecProcess` and `LeanSpecKb` (module
system, requires lean-kb); `kb` is lean-kb (`LeanUtil`, `LeanKb.*`). -/
inductive Home where
  | core | process | kb
  deriving DecidableEq, Repr

/-- What the lakefiles and the module system let a file in one home import from another. -/
def reachesHome : Home → Home → Bool
  | .process, .kb => true
  | a, b => a == b

/-- The helpers found, and the literal constructors `applied` gives them one home in. -/
inductive Helper where
  /-- `private def nb` in `LeanSpec/Reflection.lean`, `LeanSpec/Wiki.lean`,
  `LeanSpec/Codec/Reflection.lean`, `LeanSpec/Codec/Applicative.lean`, and in lean-kb's
  `LeanKb/Kb.lean` and `LeanKb/Determination.lean`. -/
  | nbReflection | nbWiki | nbCodecReflection | nbApplicative | nbKb | nbDetermination
  /-- `private def rid` and `private def runid` in `LeanSpec/Reflection.lean`,
  `LeanSpec/Wiki.lean` and `LeanSpec/Codec/Reflection.lean`. -/
  | ridReflection | ridWiki | ridCodec | runidReflection | runidWiki | runidCodec
  /-- `Wiki.itemOf` in `LeanSpec/Wiki.lean`; `reflToItem` in `LeanSpec/KbAdapter/Wiki.lean`. -/
  | itemOf | reflToItem
  /-- `NonBlank.lit` beside `NonBlank` in `LeanKb.Validated`; `ReflectionId.lit` and
  `RunId.lit` beside their types. -/
  | nonBlankLit | reflectionIdLit | runIdLit
  /-- `dups` in `LeanSpec/Core/Check.lean`; `duplicateIds` in `LeanSpec/ProcessSkill.lean`. -/
  | dups | duplicateIds
  /-- `LeanUtil.joinSep`; the alias `LeanSpec.joinSep` in `ProcessSkill`. -/
  | joinSepUtil | joinSepAlias
  /-- `private def sensitive` in `LeanKb/Kb.lean`; `containsSecret` in `KbAdapter/Wiki.lean`. -/
  | sensitive | containsSecret
  /-- `LeanUtil.splitChars`, `LeanUtil.hasInfix`, `LeanUtil.nonemptyText`. -/
  | splitChars | hasInfix | nonemptyText
  deriving DecidableEq, Repr

/-- What a helper can be a copy of: a standard-library function, or another helper. -/
inductive Original where
  | intercalate | splitOn | substringSearch | stringAny
  | helper (h : Helper)
  deriving DecidableEq, Repr

structure Sig where
  /-- The helper exists in the tree. -/
  defined : Helper → Bool
  home : Helper → Home
  /-- The two elaborated values are equal up to the names of the declarations. -/
  sameBody : Helper → Helper → Bool
  /-- The helper computes the same function as this original. -/
  copies : Helper → Option Original
  /-- The copy is the kernel-reducible form of its original, which `decide +kernel` cannot
  unfold; the reason lean-kb's `LeanUtil` gives in its docstrings. -/
  kernelReason : Helper → Bool
  /-- A `decide +kernel` proof unfolds the helper. -/
  kernelNeeded : Helper → Bool
  /-- The helper carries `@[reimplements ORIGINAL "reason"]`, which the library reads. -/
  declared : Helper → Bool
  /-- An `@[example]` or a theorem shows that the helper agrees with its original. -/
  agrees : Helper → Bool
  /-- `lake test` walks the environment and fails on two declarations with the same body. -/
  sameBodyTest : Bool
  /-- `process.apply` and `process.propose` tell the agent to search the workspace, its
  dependencies and the standard library before it writes a definition. -/
  searchFirstRule : Bool
  /-- The same skills list an undeclared duplicate or reimplementation as an antipattern. -/
  copyAntipattern : Bool

/-- The original is in scope at the helper's home: the standard library is everywhere; a
helper only where its home reaches. -/
def reachable (S : Sig) (h : Helper) : Original → Bool
  | .helper o => S.defined o && reachesHome (S.home h) (S.home o)
  | _ => true

/-- A copy of an original in scope is allowed only for its kernel-reducible form. -/
def copyJustified (S : Sig) (h : Helper) : Bool :=
  match S.copies h with
  | some o => !reachable S h o || S.kernelReason h
  | none => true

/-- No two declarations have the same body: one is the other's copy, so one goes. -/
@[requirement must]
def noIdenticalBodies (S : Sig) : Prop :=
  ∀ a b, S.defined a = true → S.defined b = true → a ≠ b → S.sameBody a b = false

/-- What is in scope is reused, not rewritten, unless the kernel needs its own form. -/
@[requirement must]
def reuseWhatIsReachable (S : Sig) : Prop :=
  ∀ h, S.defined h = true → copyJustified S h = true

/-- Every copy that stays says what it copies and shows that it agrees with it. -/
@[requirement must]
def copiesDeclared (S : Sig) : Prop :=
  ∀ h, S.defined h = true → (S.copies h).isSome = true →
    S.declared h = true ∧ S.agrees h = true

/-- The kernel-reducible forms stay: deleting them would bring back `native_decide`. -/
@[requirement must]
def kernelFormsKept (S : Sig) : Prop :=
  ∀ h, S.kernelNeeded h = true → S.defined h = true

/-- Lean finds identical bodies, so the first rule does not rest on a reviewer. -/
@[requirement must]
def duplicationCheckedByLean (S : Sig) : Prop :=
  S.sameBodyTest = true

/-- The process teaches the agent to reuse: search first, and a silent copy is an antipattern. -/
@[requirement must]
def skillsTeachReuse (S : Sig) : Prop :=
  S.searchFirstRule = true ∧ S.copyAntipattern = true

-- ─── Today: the tree on 2026-11-27 ───────────────────────────────────────────

def homeToday : Helper → Home
  | .dups => .core
  | .nbReflection | .nbWiki | .nbCodecReflection | .nbApplicative
  | .ridReflection | .ridWiki | .ridCodec | .runidReflection | .runidWiki | .runidCodec
  | .itemOf | .reflToItem | .reflectionIdLit | .runIdLit
  | .duplicateIds | .joinSepAlias | .containsSecret => .process
  | .nbKb | .nbDetermination | .nonBlankLit | .joinSepUtil | .sensitive
  | .splitChars | .hasInfix | .nonemptyText => .kb

/-- Helpers in one group have the same body. -/
def bodyGroup : Helper → Option Nat
  | .nbReflection | .nbWiki | .nbCodecReflection | .nbApplicative
  | .nbKb | .nbDetermination => some 0
  | .sensitive | .containsSecret => some 1
  | .ridReflection | .ridWiki | .ridCodec => some 2
  | .runidReflection | .runidWiki | .runidCodec => some 3
  | .itemOf | .reflToItem => some 4
  | _ => none

def copiesToday : Helper → Option Original
  | .nbWiki | .nbCodecReflection | .nbApplicative
  | .nbKb | .nbDetermination => some (.helper .nbReflection)
  | .ridWiki | .ridCodec => some (.helper .ridReflection)
  | .runidWiki | .runidCodec => some (.helper .runidReflection)
  | .reflToItem => some (.helper .itemOf)
  | .dups => some (.helper .duplicateIds)
  | .joinSepUtil => some .intercalate
  | .joinSepAlias => some (.helper .joinSepUtil)
  | .containsSecret => some (.helper .sensitive)
  | .splitChars => some .splitOn
  | .hasInfix => some .substringSearch
  | .nonemptyText => some .stringAny
  | _ => none

def kernelForm : Helper → Bool
  | .splitChars | .hasInfix | .nonemptyText => true
  | _ => false

/-- `nb` is written six times, `rid` and `runid` three times each, `sensitive` twice (once
as the public `containsSecret`), and `Wiki.itemOf` twice (once as `reflToItem`). `dups`
and `duplicateIds` do one job on two sides of the import firewall, unrelated.
`LeanUtil.joinSep` rewrites `String.intercalate` with no reason given; `LeanJson` uses it,
and lean-spec-agent uses its alias `LeanSpec.joinSep`. The three kernel-reducible forms
give their reason in a docstring, which nothing reads. No test looks for duplicates; no
skill asks for reuse. -/
def today : Sig where
  defined h := h != .nonBlankLit && h != .reflectionIdLit && h != .runIdLit
  home := homeToday
  sameBody a b := bodyGroup a != none && bodyGroup a == bodyGroup b
  copies := copiesToday
  kernelReason := kernelForm
  kernelNeeded := kernelForm
  declared _ := false
  agrees _ := false
  sameBodyTest := false
  searchFirstRule := false
  copyAntipattern := false

@[refutes] theorem today_identical : ¬ noIdenticalBodies today :=
  fun h => absurd (h .nbReflection .nbWiki rfl rfl (by decide)) (by decide)

@[refutes] theorem today_reuse : ¬ reuseWhatIsReachable today :=
  fun h => absurd (h .joinSepUtil rfl) (by decide)

@[refutes] theorem today_declared : ¬ copiesDeclared today :=
  fun h => absurd (h .nonemptyText rfl rfl).1 (by decide)

@[refutes] theorem today_checked : ¬ duplicationCheckedByLean today := by
  intro h; cases h

@[refutes] theorem today_skills : ¬ skillsTeachReuse today :=
  fun h => absurd h.1 (by decide)

-- ─── Applied: the tree after apply ───────────────────────────────────────────

/-- `NonBlank.lit`, `ReflectionId.lit` and `RunId.lit` replace every `nb`, `rid` and
`runid`. lean-kb exports `sensitive` as `Kb.containsSecret`, which `KbAdapter` reuses, and
`KbAdapter` uses `Wiki.itemOf`. `LeanUtil.joinSep` and its alias are gone; `LeanJson`
writes `String.intercalate`. `dups` stays as `Core.duplicates`, since Core cannot import
a module-system package, declared `@[reimplements LeanSpec.duplicateIds]` with examples
on which both agree; the kernel forms are declared with lean-kb's `LeanKb.Agreement`
as evidence. `lake test` fails on equal bodies or a copy without evidence, and
`process.proposeChange` and `process.applyChange` carry the rule and the antipattern. -/
def applied : Sig where
  defined
    | .nbReflection | .nbWiki | .nbCodecReflection | .nbApplicative
    | .nbKb | .nbDetermination
    | .ridReflection | .ridWiki | .ridCodec | .runidReflection | .runidWiki | .runidCodec
    | .reflToItem | .joinSepUtil | .joinSepAlias | .sensitive => false
    | _ => true
  home h := if h == .containsSecret then .kb else homeToday h
  sameBody _ _ := false
  copies
    | .dups => some (.helper .duplicateIds)
    | .splitChars => some .splitOn
    | .hasInfix => some .substringSearch
    | .nonemptyText => some .stringAny
    | _ => none
  kernelReason := kernelForm
  kernelNeeded := kernelForm
  declared _ := true
  agrees _ := true
  sameBodyTest := true
  searchFirstRule := true
  copyAntipattern := true

@[satisfies] theorem applied_identical : noIdenticalBodies applied :=
  fun _ _ _ _ _ => rfl

@[satisfies] theorem applied_reuse : reuseWhatIsReachable applied := by
  intro h; cases h <;> decide

@[satisfies] theorem applied_declared : copiesDeclared applied :=
  fun _ _ _ => ⟨rfl, rfl⟩

@[satisfies] theorem applied_kernel : kernelFormsKept applied := by
  intro h; cases h <;> decide

@[satisfies] theorem applied_checked : duplicationCheckedByLean applied := rfl

@[satisfies] theorem applied_skills : skillsTeachReuse applied := ⟨rfl, rfl⟩

-- ─── A counter-model for the row today satisfies ─────────────────────────────

/-- The wrong fix: every reimplementation goes, the kernel forms with it, and the
proofs that unfold them fall back to `native_decide`. -/
def purist : Sig := { applied with
  defined := fun h => applied.defined h && applied.copies h == none }

@[refutes] theorem purist_fails : ¬ kernelFormsKept purist :=
  fun h => absurd (h .splitChars rfl) (by decide)

-- ─── The statement: the review record ────────────────────────────────────────

spec_statement statement for LeanSpec.Spec.Reuse

-- Propose phase: every row is `model`, refuted by `today` or by `purist`, so no row is
-- vacuous, and the mark is about `applied`, a model of the tree written by hand.
#guard statement.rows.size == 6
#guard statement.rows.all (·.bar == .evidenced)
#guard statement.rows.all (·.status == "model")
#guard statement.rows.all fun r => !r.gaps.contains .vacuous
#guard statement.verified
#guard statement.mark == "lean-spec-verified at evidenced"

end LeanSpec.Spec.Reuse
