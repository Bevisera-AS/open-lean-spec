# Changelog

All notable changes to **lean-spec** are documented here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and the project adheres to
[Semantic Versioning](https://semver.org/spec/v2.0.0.html).

Unless noted otherwise, every release builds clean (`lake build`), passes the suite
(`lake test`), and all guarantees rest on the Lean kernel and the three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) — no `sorry`. From 1.1.0 there is
no `native_decide` either, and `lake check --paranoid` accepts the
development (see `LeanSpec/Kb.lean`'s trust-boundary note).

## [Unreleased]

### Added
- `LeanSpec/Logic/Demo/Hydrology.lean`: a worked domain vocabulary. Quantities are
  indexed by their unit, the vocabulary is three `@[grind]` predicates, and `grind`
  closes the three rows of a one-step bucket model and refutes three wrong designs.
- `LeanSpec/Spec/Layering.lean`: the layering of the five packages (lean-spec,
  lean-agent, lean-kb, lean-spec-agent, business-kb) as a spec, with the two memory
  planes, reflect and provenance. `today` is a counter-model and `proposal` a model;
  every row is `model` until the lakefiles change.
- `bench/Findings.lean`: `layering`, the findings of the layering review of
  2026-10-29 (five open, four fixed and kept as experience).
- `LeanSpec/Spec/ReadBack.lean`: read-back, the label against the claim, as a spec. A
  reader who is not the author restates the claim without seeing the docstring and a
  judge compares the two; the verdict is reported, never evidence. Ten counter-models
  and the model `proposal`; every row is `model` until `Logic.Core` ships a read-back.
  `lean-spec-logic-statement` prints its statement.
- `docs/spec-drift.md`: the bench results, moved out of the top of the README.
- `LeanSpec/Spec/Reuse.lean`: no duplicates, no reinvention, as a spec. Six rows:
  no two declarations with the same body, reuse what is in scope unless the kernel
  needs its own form, every remaining copy declared with agreement evidence, the
  kernel forms kept, a Lean test for identical bodies, and skills that teach reuse.
  `today` and `purist` are counter-models; `applied` models the tree after apply.
- `@[reimplements ORIGINAL "reason"]` (`LeanSpec.Core.Reimplements`): a copy that must
  exist (the kernel cannot unfold the original, or an import firewall hides it) says
  what it copies and why; `reimplementations env` reads them.
- `lake test` runs `#no_identical_bodies` (two definitions of lean-spec, `LeanJson` or
  lean-kb with the same type and body fail the build; test modules are exempt) and
  `#reimplementations_agree` (every declared copy has true agreement evidence), in
  `LeanSpec/Tests/Reuse.lean`.
- `ReflectionId.lit` and `RunId.lit`, and from lean-kb `NonBlank.lit` and
  `Kb.containsSecret`: the one literal constructor for each type and the one secret
  check.
- `process.proposeChange` and `process.applyChange` ask the agent to search the
  workspace, its dependencies and the standard library before writing a definition,
  and list an undeclared copy as an antipattern; `spec help` says the same.
- `bench/Findings.lean`: `reuse`, the findings of the reuse review of 2026-11-27 (ten
  fixed, two open downstream).

### Changed
- Toolchain is Lean 4.37.0-rc2 (`lean-toolchain`, `ci/Dockerfile`). Its `Json.parse`
  rejects duplicate object keys, so the big-literal `json%` path keeps the last value of
  a repeated key itself, as the stock macro does. `ImportedConsts` has no `toList`;
  `#no_identical_bodies` iterates `toArray`.
- Requires lean-kb v0.2.0: `NonBlank.lit`, `Kb.containsSecret` and `LeanKb.Agreement`,
  and no `LeanUtil.joinSep`.
- `Core.Check`'s private `dups` is the public `LeanSpec.Core.duplicates`.
- `LeanJson` no longer imports `LeanUtil`.
- `Tests.KernelPredicates` checks only `validProcessSkillId`; the lean-kb forms are
  checked in lean-kb.

### Removed
- `LeanSpec.joinSep` (use `String.intercalate`), `KbAdapter.containsSecret` (use
  `Kb.containsSecret`) and `KbAdapter.reflToItem` (use `Wiki.itemOf`; its lemmas are
  now `KbAdapter.itemOf_id` and `KbAdapter.itemOf_provenance`).

## [3.1.0] — 2026-10-29

The bar: how proved a requirement must be is the author's to say, and `report`
says where the evidence falls short of it. And the knowledge core is its own
package, lean-kb.

### Added
- `Bar` (`tested`, `evidenced`, `proved`): a word on the attribute
  (`@[requirement must proved]`, in either order with the level) or the spec's
  default (`spec_bar evidenced`); without either, `tested` over `IOSig` and
  `proved` over any other signature. `Gap.blocksAt`, `Row.bar`, `Row.kernelMeets`,
  `Statement.weakestBar`, `Statement.mark`.
- `report`: `bar` and `meets` per row, status `evidenced` (tested, with a sorry-free
  general `@[evidence]` theorem), `sorry` on each evidence entry, a last line with
  the mark; exit 0 iff every `must` row meets its bar. `check` lists `sketched`
  evidence and the bar. `statement` prints `bar` and `kernel-meets`.
- Bench: `--bar` on `run.py`, `--bars` on `batch.py`, a bar on `subagent.py prep`;
  the Lean target's brief asks for what the bar needs; `check.py` records a
  `spec_report` summary (rows below their bar, sketches, the mark); `smoke.py`
  covers a Lean-target workspace with a sketch, a broken proof and two bars.

### Changed
- The knowledge core moved to the package
  [lean-kb](https://gitlab.com/bevisera/open-lean-kb) v0.1.0, which lean-spec
  requires: modules `LeanKb.Kb`, `LeanKb.Determination`, `LeanKb.WikiAccess`,
  `LeanKb.Validated` and `LeanUtil` (were `LeanSpec.Kb`, `LeanSpec.Determination`,
  `LeanSpec.WikiAccess`, `LeanSpec.Validated`, `LeanUtil` here). Declaration names are
  unchanged, so only import lines change. The agent library `LeanSpec` still imports
  neither; `LeanSpecProcess` and `LeanSpecKb` do.
- `process.reflect`: the antipattern is changing a skill, requirement or steering
  straight from a reflection instead of setting `promoted` for the human gate.
- A theorem under `@[evidence]` or `@[refutes]` that depends on `sorry` is a
  sketch, recorded with a flag and never counted, instead of a compile error. A
  sketched counter-model leaves the row `vacuous`.
- The mark names the weakest bar among the `must` rows:
  `lean-spec-verified at tested|evidenced|proved`. `model-only` blocks at `proved`
  alone, so a spec proved of a model is held to `evidenced` (the Theme demo says
  `spec_bar evidenced`).
- Lean-target workspaces: theorems in `Evidence.lean`, built by `spec` (check,
  statement, report) and not by `prog` or `spec-test` (what `./test.sh` runs), so a
  proof never stops the loop. `Prog.lean` no longer imports `Spec`.
- `ReqView.evidence` carries `(name, general, sketch)`; `Row.evidence` is
  `EvidenceRow`; `Row.sketchedCounters`.

## [3.0.0] — 2026-10-27

lean-spec and lean-spec-core merged into one package: the surface the bench showed
cuts tokens and drift (plain Lean values, examples as the tests, a `check` whose
rules are error lines, a manual printed by `help`) and the kernel evidence model of
2.0 (requirements as `Prop`s, witnesses read off their type, counter-models,
sign-offs with digests, the statement). Plan and record: `docs/lean-spec-3-plan.md`.

### Added
- `LeanSpec.Core` (from lean-spec-core, with its history): `Ex`, `IOSig`, `Req.holds`,
  `IOReq`, big `json%` literals, the JSON runner, structural checks and the `spec` CLI
  (`help`, `check`, `emit`, `test PROG`, `statement`, `report PROG`). A workspace's
  `main` is `LeanSpec.Core.cli spec% statement% args`.
- One requirement model: a black-box program is an `IOSig`, and `Req.holds [examples]`
  or `IOReq pre post` is a `Prop` over it, so every Logic facility applies. Examples live
  in a `Req.holds` body or on an `@[example R]` def; `spec%` reflects them for the CLI.
- `@[evidence R₁ R₂]`: a sorry-free theorem supporting requirements, linked by a name
  resolved at elaboration. It never closes a row; only `@[satisfies]` does.
- Levels and traceability: `@[requirement must user]`; `@[refines]` on a theorem
  `… → R₁ S → R₂ S → U S` reads parent and children off the type, and the statement
  closes a user row (`refined`) once its children are closed, or reports `child-open`
  and `unrefined`.
- `report PROG`: the statement merged with a test run, one JSON object per requirement;
  a row the kernel left open is `tested` when every example passes. Exit 0 iff no
  `must` row is open. Row status `refined`; gaps `unrefined`, `child-open`,
  `via-refinement`; witness rows record `general` (quantifies over an input).
- The requirement digest covers attached examples, so for a black-box requirement a
  changed, added or dropped example moves the digest and turns a sign-off stale.
- `LeanSpec/Logic/Demo/Lru.lean`: the whole chain in one file.
- `LeanSpec.Finding` and `Finding.toReflection`: a reviewer's finding becomes a
  `Reflection` with the run as provenance; `bench/Findings.lean` holds every round's.
- `Workflow/Roles.lean`: `refereeGates`, `roleBuilder`, `roleReviewer`; skillsets
  `spec-builder` and `spec-reviewer` beside `spec-change`; the four phase skills
  rewritten for the merged surface.
- `bench/`: the Markdown-vs-Lean benchmark (harness, four tasks, scored results,
  typed findings), from lean-spec-core. Round 5 adds a value comparator for the
  Markdown arm (`jeq`), the `logic` arm, the propose gate (`run.py --gate`, a
  reviewer session accepting each spec change), `batch.py`, `smoke.py` (the
  referee on a known workspace per arm, no model, in CI) and 96 scored runs. The
  decisions it settled: `Req.holds` stays the default surface for black-box
  programs and the reviewer gate is an option, not the default loop.
- `Tests/ImportFirewall` also fails the build if `LeanSpec`, `Core` or `Logic` import
  the process or knowledge layer.

### Changed
- Three libraries: `LeanSpec` (Core + Logic, plain modules, what an agent imports and
  the only thing a workspace builds), `LeanSpecProcess` (Validated, codecs, process
  skills, workflow, traces, reflections, findings) and `LeanSpecKb` (Kb, Determination,
  Wiki, its store and access). Module names and directories are unchanged.
  `LeanSpecLogic.lean` is gone; `LeanSpec.lean` is that root.
- `LeanSpecSigned`, not a default target: the Theme demo (a `@[sign_off]` axiom by
  design) and the Logic tests (deliberate `sorry` and axioms). `lake check --paranoid`
  covers exactly what rests on the standard axioms; `lake build LeanSpecSigned` and
  `lake test` still build and check these.
- `LeanSpec.Logic.Core` imports `Lean.Elab.Command`, `Lean.Util.CollectAxioms` and
  `Lean.DocString` rather than all of `Lean`, so the export the checkers replay is
  the development, not the compiler.
- CI `verify` also builds `LeanSpecSigned` and checks `bench/Findings.lean` and the
  big-literal fixture.
- `lake check --paranoid` accepts the three default libraries with all six checkers
  (91,898 declarations, nine minutes in the CI image); see
  `docs/lake-check-paranoid-report.md`, section 3.0.

### Fixed
- `@[refutes]` refuses a theorem that depends on `sorryAx`, as `@[evidence]` and
  `@[refines]` do. Counter-models reach `gaps` as a count, so a counter-model Lean had
  recovered with `sorry` used to clear `vacuous`.
- `report`: a row with a failing example is `open` whatever the kernel's verdict. A
  `@[satisfies]` theorem about a model (status `model`) used to override the test run
  of the program, and the exit code with it. The rule is `reportStatus`, guarded.
- `help` names the proof surface: `@[satisfies]` with its `R impl` shape, `@[shipped]`,
  `@[refutes]`, what a missing one costs (`model`, `vacuous`), and that the mark
  requires neither. `bench/smoke.py` asserts `mark none` on its example-only spec and
  the open row on a broken program.

### Migration

| from | to |
|---|---|
| 1.x `requirement "R1" … shall "…"` sugar, given/when/then | `@[requirement must] def R1 : Sig → Prop := …`; the sentence is the docstring |
| 1.x `Change`/`Delta`, `Snapshot`, `Store`, `Emit`, `Precedent` | the `git diff` of `Spec.lean`, `lake exe spec check`, the digests in `report`; a decision is a `Reflection` in `LeanSpecKb` |
| core `req "R1" "text" [ex …]` in a `Spec` list | `/-- text -/ @[requirement must] def R1 : IOSig → Prop := Req.holds [ex …]` |
| core `@[req "R1"] theorem t …` | `@[evidence R1] theorem t …` (supports) or `@[satisfies] theorem t : R1 impl` (closes) |
| core `check`/`emit`/`test` on `spec` | the same subcommands of `lake exe spec`, plus `statement` and `report PROG`; `main` is `LeanSpec.Core.cli spec% statement% args` |
| `import LeanSpecLogic` / `LeanSpec.Logic.Core` for the attributes | `import LeanSpec` (Core and Logic); process and Kb modules unchanged, in `LeanSpecProcess` and `LeanSpecKb` |

The merge matrix, component by component, is `docs/lean-spec-3-plan.md`, section 3.

### Removed
- lean-spec-core's `req`/`Spec`/`@[req "R1"]` (string ids; `check` once accepted an
  unknown id) in favour of `@[requirement]`, `@[example]` and `@[evidence]`.
- `spec diff` and `statement --json`, built in step 6 and removed the same day: a
  saved statement is Snapshot and Store by another name, and the proposal is the
  `git diff` of `Spec.lean`, read with `check` and the digests in `report`.


## [2.0.0] — 2026-10-23

Requirements are now only Lean propositions (`LeanSpec.Logic`). The 1.x requirement
layer is gone.

### What 1.x guaranteed, plainly
A 1.x `Requirement` was text: a `shall` string and given/when/then scenarios. Its
proofs showed that text was well-formed: non-blank strings, a valid id, at least one
scenario, a non-blank reason on a deferred check, JSON that round-trips. They said
nothing about whether the product did what the text said. `check executable` was a
claim that a test existed, not a proof. The "lean-spec-verified" mark covered the
shape of prose, not behaviour.

### What 2.0 checks instead
- A requirement is `@[requirement must|should] def R : Sig → Prop`. The claim is the
  `Prop`; a docstring is a label only.
- Evidence is a `@[satisfies]` theorem `R impl`, checked by the kernel. The
  requirement it proves is read off its type, so it cannot be attached to the wrong one.
- A `@[refutes]` counter-model `¬ R bad` shows the `Prop` is not vacuous.
- `@[shipped]` separates proofs about the product from proofs about a model of it.
- What code cannot prove is a named person's `@[sign_off who "digest"]` axiom; a
  changed requirement changes its digest and the sign-off goes stale.
- `spec_statement` lists, per requirement, its witnesses, axioms, counter-models and
  open gaps (`no-witness`, `uses-sorry`, `non-standard-axiom`, `awaiting-sign-off`,
  `stale-sign-off`, `model-only`, `vacuous`). The mark holds when every `must` row
  is closed.

### Removed
- The prose layer: `Requirement`, `Scenario`, `CheckStatus`, the 1.x `Strength`
  (`LeanSpec.Types`), the `spec` command and `registeredSpecs%`, the `requirement`
  sugar, `DesignUnit` and the target-language policy, `Change`/`Delta`, the spec
  snapshot, precedents, archive, the `.lean` emit and the store, their JSON codecs,
  `verification_statement`, the KB adapters for requirements and archives, the 1.x
  demos and their tests.
- `lean-spec` CLI commands `decode-requirement`, `show-snapshot`, `validate-change`,
  `check-precedents`, `archive`, `export-skills`. It keeps `list-skillsets`,
  `boot-plan`, `show-skillset`.
- The `lean-spec-verification` executable; `lean-spec-logic-statement` prints the
  demo statements.
- `Wiki`'s `ReflectedChange` and `archiveWithReflections`.

### Changed
- `ProcessSkill` moved from `LeanSpec.Types` to `LeanSpec.ProcessSkill`; its names
  are unchanged. Import `LeanSpec.ProcessSkill` (or `LeanSpec`).
- A Wiki promotion is now a `PromotionProposal` (the requirement it targets and the
  reflections that motivated it); `Wiki.proposePromotion` keeps its capability and
  coherence checks. Acceptance is a human sign-off.
- `defaultStoreDir` and `writeFileAtomic` moved to `LeanSpec.WikiStore`.
- The `spec-change` skills now teach Props, theorems, counter-models and sign-offs
  instead of DesignUnits and `shall` labels. Skill ids are unchanged.
- `lake test` also builds `LeanSpec.Logic.Tests`.

### Kept
`LeanSpec.Logic.Core`, `ProcessSkill`, `Skillset`, `Workflow.*` (incl. `Catalog`,
`BootClosure`), `Kb`, `WikiAccess`, `Wiki`, `WikiStore`, `Reflection`, `Trace`,
`Validated`, `LeanUtil`, `LeanJson`.

## [1.1.0] — 2026-10-17

### Added
- `docs/lake-check-paranoid-report.md`: what `lake check --paranoid` found before and
  after this change, why, and how to reproduce it.
- README credits OpenSpec as the inspiration and notes the name clash with
  `paulch42/lean-spec`, a project with a different goal.
- **CI runs `lake check --paranoid`, sandboxed.** A new `kernel-check` job in
  `.gitlab-ci.yml` runs on merge requests, on `main` and on tags, and fails on any
  checker rejection or non-standard axiom. It needs a runner that starts containers
  privileged, because `bwrap` needs user namespaces. The public repository's GitHub
  mirror gets `.github/workflows/ci.yml` with the same `verify` and `kernel-check`
  jobs. Confirmed locally in the CI image: with the sandbox on, all six checkers
  accept.
- The CI image (`ci/Dockerfile`) is Lean 4.35.0 and adds `bubblewrap` and
  `/run/user`, which the sandbox needs.

### Changed (build)
- **The executables are no longer default targets.** `lake build` builds the library,
  demos and test modules. Build the executables with
  `lake build lean-spec lean-spec-verification`. This change lets `lake check` work
  directly: it imports all default targets together, and each executable defines
  `main`.

### Changed
- **No `native_decide` anywhere; every proof is checked by the kernel.** All ~460
  `by native_decide` obligations are now `by decide +kernel`, which adds no axiom.
  Under Lean 4.35.0, `lake check --paranoid` accepts all 68 modules (93,001
  declarations) with all six checkers: Lean's kernel, its hardened-allocator variant,
  lean4lean, nanoda, and the verified kernels con-leche and con-ron. Before this
  change, nanoda, con-leche and con-ron rejected the development over its 288
  `native_decide` axioms.
- To make that possible, the predicates behind those proofs are written over `List`,
  which the kernel evaluates, instead of the `String`/`Array` API, which it does not:
  `nonemptyText`, `ValidRequirementId` (new `LeanUtil.splitChars`), process-skill ids,
  secret detection (new `LeanUtil.hasInfix`, replacing `splitOn "SECRET:"`),
  `coherentVia`, `RoleInBoot`, and the catalog invariants (the Kahn acyclicity check
  now runs on lists). Their meaning is unchanged. Definitions those proofs unfold
  across modules are `@[expose]`, including the defs generated by `spec` and `skill`.
- The snapshot emitter writes `by decide +kernel`. Stores written with
  `by native_decide` still parse. The spec digest of an emitted snapshot changes
  accordingly.
- Toolchain is Lean 4.35.0; deprecated lemma names are updated (`dif_pos` →
  `dite_eq_left`, `eq_false_of_ne_true` → `Bool.eq_false_of_ne_true`, …).
- Demo theorems `roundTripCheck_holds` and `referencePointsCheck_holds` are now
  genuinely kernel-checked, as their docs already claimed, and so are the redaction
  lemmas `redactMarker_clean`, `redactedLearning_clean` and `specRedacted_clean`.

### Removed
- `parse_emit_empty_isOk` (a `native_decide` theorem about one concrete value) is now a
  `#guard`. The kernel cannot evaluate the emit/parse string pipeline, and a
  compiler-trust axiom in the export makes external kernels refuse the whole project.
  The test suite keeps the check.

### Fixed
- **The `requirement` sugar is now fail-closed.** An unknown `strength` word (e.g.
  `strength wont`) used to become `shall` silently; it is now an error, as it already
  was on the JSON wire. `strength shall` is matched explicitly instead of through
  the fallback.
- `check executable "…"` with a stray reason string is now an error instead of being
  ignored.
- Sugar errors are reported at the offending token with a plain message
  (`check deferred` without a reason, unknown check kind, non-string field) instead
  of "elaboration function for `requirementCmd` has not been implemented". The
  handler is a command elaborator; a scenario missing a clause (e.g. no `then_`) is
  a parse error only, no longer an array-index panic.
- **Duplicate scenario names within one requirement** are rejected by the `spec`
  command (and so by the sugar). Scenario names identify open obligations in the
  verification statement, so two equal names could let one obligation hide another.

### Added
- `LeanSpec/Tests/Sugar.lean`: `#guard_msgs` regression tests pinning each rejected
  sugar input and its message.

### Changed
- README states that the project is very much a work in progress.

## [1.0.0] — 2026-10-01

### Added
- **Verification statement.** `verification_statement <name> for <snapshot>` is a
  build artefact: what was proved, the requirement ids those proofs attach to, the
  axioms `#print axioms` (`collectAxioms`) reports — including `native_decide`
  auxiliary axioms — and the obligations still open. The `lean-spec-verified` mark
  is that statement. It covers the proved rows only. `sorryAx` keeps a row outside
  the mark. The canonical text round-trips (`emitVerificationStatement` /
  `parseVerificationStatement`).
- The statement names the **Lean toolchain** that checked the proofs and a
  **spec digest** (`fnv1a64:` over the canonical spec source, `specDigestOf`).
  A statement edited to claim another spec or toolchain no longer `certifies`.

### Changed
- The theme demo theorem `toggleDarkCheck_of_light` is now kernel-checked with
  `decide` instead of `native_decide`; its statement lists only `propext`.

## [0.9.0] — 2026-08-31

The **dependency-graph + boot-closure** epic, plus the clean split from the sibling
agent packages. `ProcessSkill` gains first-class `requires` edges, `Catalog` proves
the graph is registered and acyclic, and a deterministic transitive boot closure
removes hand-listed dependency arrays. Additive over 0.8.x — `requires` defaults to
`#[]`, keeping every existing skill and catalog source-compatible.

### Added
- **`ProcessSkill.requires : Array ProcessSkillId := #[]`** — first-class
  dependency edges. The codec gains a `label "requires" (list procId)` factor and
  `validate_sound` / `validate_complete` are re-proved unchanged.
- **`Catalog` dependency invariants**: `AllRequiresRegistered` (every required id
  resolves to a registered skill) and `RequiresAcyclic` (a fuelled Kahn reduction,
  fuel = `skills.size`), both `Decidable` and threaded through `Catalog.of`
  (rejecting unregistered requires, and cycles with a new `.requiresCycle`
  validation issue), `of_sound`, `of_complete`, and `wellFormed` /
  `wellFormed_eq_true`.
- **`Catalog.bootClosure`** (`LeanSpec/Workflow/BootClosure.lean`): the declared
  boot skills plus all transitive `requires`, in a deterministic order (a function
  of catalog + skillset only, no hash-set iteration). Determinism is proved
  (`bootClosure_congr`); contains-boot, contains-role, nodup, and transitive
  closure are validated as `#guard`s on the concrete `specChange` catalog.

### Note on proof strength
- Boot-closure properties 1–4 are validated on the concrete catalog rather than as
  open-variable theorems; determinism (property 5) is a general theorem.
  Strengthening 1–4 to general theorems is a tracked follow-up. No `sorry`, no new
  `axiom`.

### Removed
- **Every reference to the sibling agent packages.** `lean-agent` and
  `lean-spec-agent` are separate projects; the split is clean, so nothing here
  points at them any more.
  - `LeanSpec/Demo/LeanAgentPlan.lean` — a backlog for `lean-agent` parked in this
    tree because that package may not import `LeanSpec.*`. It was never in the
    lakefile globs, so its `#guard`s never ran.
  - The eight `moved:` CLI pointers (`live-ping`, `ask`, `replay-transcript`,
    `extract-live`, `ask-host`, `ask-search`, `ask-catalog`,
    `export-host-proposal`) and the `moved` helper. Unknown commands now print the
    usage line, as any other unknown command does.
  - The agent and bridge clauses of the import firewall, and the `assertMissing`
    checks for `LeanAgent*` / `LeanSpecAgent*` trees. **Kept:** the invariant that
    still has force — `LeanUtil` and `LeanJson` must not import `LeanSpec.*`, so
    the shared helpers stay below the spec types.
  - The `proposeChange` Path A / Path B rule, which existed only to name the
    bridge as the untrusted-JSON path.

## [0.8.1] — 2026-08-31

### Added
- **A CI pipeline** (`.gitlab-ci.yml`, `ci/Dockerfile`). `verify` runs `lake build`
  and `lake test` on merge requests, on the default branch, and on tags — making
  the standing claim at the top of this file a continuous check rather than an
  assertion, and running it on Linux, a second platform from the macOS development
  machine. That distinction is load-bearing here: `native_decide` compiles and
  *executes* at each of its use sites, so CI re-runs those decisions rather than
  re-reading them.

  There is no maintained upstream Lean image to build on
  ([leanprover/lean4#6996](https://github.com/leanprover/lean4/issues/6996)), so
  the environment is defined in `ci/Dockerfile` and pinned. The first pipeline
  needs no preparation: it installs the toolchain named in `lean-toolchain` and
  caches it. A manual `build-ci-image` job builds and pushes that image to the
  project's Container Registry and prints its digest; setting the `LEAN_CI_IMAGE`
  project variable to the digest then skips the install. No source changes.

### Fixed
- The `[0.8.0]` compare link, missing from the link block.

## [0.8.0] — 2026-08-31

The **agent-knowledge governance** epic (Track LW): capability-gated maintenance
and promotion of the agent-experience store, plus a sensitivity classification that
consolidation can only raise. All additive — existing wire fixtures and round-trip
proofs are unchanged. Design notes in `docs/lw0-agent-knowledge-governance-design.md`.

### Added
- **`WikiAccess`** (`LeanSpec/WikiAccess.lean`): a closed capability, ordered
  `none < readEffective < maintain < promoteCandidate`, with gate predicates
  (`canRead` / `canMaintain` / `canPropose`) and capability-inclusion proofs. The
  mapping from a principal/authority to a level is left to downstream policy.
- **`Classification`** (`LeanSpec/Classification.lean`): an opaque, totally ordered
  sensitivity lattice (`open_ < internal < sensitive`) with `join` and lattice proofs
  (`join_comm`, `join_self`, `le_join_left`/`right`, `join_bottom`). The library
  assigns no meaning to the levels; downstream maps its audiences onto them.
- **Capability-gated entry points** on `Wiki`: `recordWith` (maintainer fold,
  requires `canMaintain`) and `proposePromotion` (requires `canPropose` **and**
  Wiki-coherence, so no fabricated-provenance proposal reaches the human gate), with
  `AccessError` and refuse/ok proofs. Acceptance remains the existing human gate
  `archiveWithReflections` — `promoteCandidate` is proposal authority only, so the
  single agent→authority valve is preserved.

### Changed
- **`Reflection` carries a `classification`** (default `Classification.bottom`).
  `Reflection.merge` (and thus `Wiki.record` consolidation) takes the **join** of the
  inputs' classifications: `merge_preserves_classification` and
  `merge_classification_ge_left` prove consolidation can only raise sensitivity, never
  lower it. The codec gains one optional field (composed with the existing applicative
  product); absent-on-the-wire decodes to `bottom`, mirroring `promoted → .noAction`,
  so all prior fixtures decode unchanged.

### Guarantees and non-goals
- Proved: capability gating (refuse below the required level), Wiki-coherence of any
  proposed promotion, and classification-join preservation through consolidation.
- Not claimed: that any reflection is true or useful (the agent store stays
  lower-assurance than the spec store), and no disclosure audiences, `RolePolicy`, or
  separation-of-duties — those are downstream company-pack policy.

## [0.7.2] — 2026-08-31

### Added
- **Apache-2.0 license.** `LICENSE` (full Apache License 2.0 text), `NOTICE`
  (Copyright 2026 Bevisera AS), a `CHANGELOG.md`, and a License section in the README.
  No source changes.

## [0.7.1] — 2026-08-31

### Changed
- **`Wiki` adopts the generic `Kb.Store.record`.** `Wiki` now wraps a
  `Kb.Store Reflection RunId` (all entries at `.provisional`); `record` is two
  `Store.record` consolidations (fold provenance into the content-canonical node,
  keep the reflection as a primary) plus the `supersedes` edge. The bespoke
  `unique_push` / `unique_replace` / `map_preserves_ids` / `not_has_not_mem` lemmas
  and the `pushFresh` / `upsertCanonical` machinery are deleted (net −52 lines).
  `Wiki.entries` reads the merged `item.provenance` back into `derivedFrom` (the
  store's provenance is the source of truth after a consolidation).

## [0.7.0] — 2026-08-31

The **codec-functor** epic: a proof-carrying codec algebra, and every record
validator migrated onto it. Net −102 lines despite adding the reusable algebra.

### Added
- **A codec algebra** (`LeanSpec/Codec/Applicative.lean`): a `Codec R D` bundle
  (decode + encode + `sound` + `complete` as fields) with combinators `prod`,
  `imap`, `comap`, `refine` (cross-field constraints), `label` (per-field error
  paths), `list`, `nonEmpty`, `optional`, and atomic codecs `nonBlank` / `reqId` /
  `procId` / `passthrough`. Each round-trip is proved once.
- A generic `parseList` combinator (collapsing the three hand-rolled list parsers).

### Changed
- **All record validators re-expressed as codec compositions**, deleting their
  bespoke `Raw`/`validate`/`_sound`/`_complete` split-chains: Supersedes, Reflection,
  ProcessSkill, Skillset, Scenario, Requirement, DesignUnit. The sum types
  `CheckStatus` and `Delta` are wrapped as `Codec` values (used as field codecs).

## [0.6.0] — 2026-08-30

### Added
- **Generic consolidation write-path** `Kb.Store.record` (insert-or-consolidate),
  with `uniqueIds`-preservation and provenance-preservation proved once.
- **`Wiki` unique-id invariant and content-canonical consolidation.** Recording a
  learning mints a content-canonical node (id derived from the learning) and *keeps
  the originals* as superseded primaries linked by stored `supersedes` morphisms, so
  history referencing the original ids still resolves.
- A JSON codec for morphisms; the `Wiki` store round-trips its `relations`, and
  `decodeWiki` re-establishes the uniqueness invariant fail-closed.

### Fixed
- **Duplicate `LeanSpec.KbAdapter.toItem` symbol** that broke the `LeanSpec:shared`
  link (two `@[expose]` defs of the same name across adapter modules). Renamed per
  payload (`reflToItem` / `attrToItem`).

### Changed
- **Finalised the consolidation core:** `Determination.defeated` delegates to the
  generic `Kb.defeated`, the morphism→relation mapping and presence predicate live
  once, and the twin `Wiki.hasId`/`present` collapse — removing the last duplicated
  defeat/mapping/presence logic.

## [0.5.1] — 2026-08-30

### Changed
- **Typed ids** (`RunId`, `ReflectionId`) close the string-addressing seam so a
  morphism endpoint or citation cannot silently mix id kinds.
- **`Wiki` migrated onto the `Kb` core in place** — delegate to the generic
  provenance-union and defeasible-resolution rather than reimplementing them.
- Audited `native_decide` vs `decide` across the guarantees and documented the trust
  boundary.

## [0.5.0] — 2026-08-30

Baseline for this changelog. The generic, assurance-indexed `Kb` core; the attributed
archive gate (recording *who* accepted *what*); and the human-authority spec store
(Requirement / Design / Determination / Precedent) alongside the agent-experience
Wiki layer.

[0.9.0]: https://gitlab.com/bevisera/lean-spec/-/compare/v0.8.1...v0.9.0
[0.8.1]: https://gitlab.com/bevisera/lean-spec/-/compare/v0.8.0...v0.8.1
[0.8.0]: https://gitlab.com/bevisera/lean-spec/-/compare/v0.7.2...v0.8.0
[0.7.2]: https://gitlab.com/bevisera/lean-spec/-/compare/v0.7.1...v0.7.2
[0.7.1]: https://gitlab.com/bevisera/lean-spec/-/compare/v0.7.0...v0.7.1
[0.7.0]: https://gitlab.com/bevisera/lean-spec/-/compare/v0.6.0...v0.7.0
[0.6.0]: https://gitlab.com/bevisera/lean-spec/-/compare/v0.5.1...v0.6.0
[0.5.1]: https://gitlab.com/bevisera/lean-spec/-/compare/v0.5.0...v0.5.1
[0.5.0]: https://gitlab.com/bevisera/lean-spec/-/tags/v0.5.0
