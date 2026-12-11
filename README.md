# lean-spec

Teach agents to write requirements in **Lean 4** — not Markdown, not JSON.

> **Status: very much a work in progress.** lean-spec is early, experimental
> software. The surface syntax, store format and APIs still change between
> releases, often without a migration path, and parts of the design are still
> being worked out. Version numbers mark our own releases; they are not a
> stability promise. Use it to explore the idea, and expect rough edges. Bug
> reports are welcome.

A requirement is a Lean `Prop` over a design signature. Evidence is a theorem
the kernel checks, or a test run `report` records; the author says per
requirement how far it must reach (the bar: `tested`, `evidenced`, `proved`), and
the report says where it falls short. There are no requirements in prose: a
docstring is a label, never the claim. The source is
[`LeanSpec/Logic/Core.lean`](LeanSpec/Logic/Core.lean); `lake build` is the check.

## What the bench showed

With the same brief, tasks and models, an agent that writes the spec as Lean
declarations with examples builds the same program with fewer output tokens (about
half on Haiku, 70% on Sonnet) and its spec drifts less: 0 of 32 Lean runs in round 5
against 2 of 16 Markdown runs. No run wrote a theorem, so what the bench measured is
the example discipline, not the kernel evidence. The tables, the corrections between
rounds and the open questions are in [`docs/spec-drift.md`](docs/spec-drift.md).

## The loop

Three parts, two of them agents, one a program:

- the **builder** writes `Spec.lean`, one `@[requirement]` declaration per requirement
  with its examples, then the program, in one workspace;
- the **referee** is `lake exe spec check` (structure), `./test.sh` (the examples
  against the program), `./next` (the next change request, only when the tests
  pass) and `report` (the statement merged with a test run);
- the **reviewer** reads the proposal before apply and audits the result into typed
  `Finding`s, which become `Reflection`s with the run as provenance.

The phases are OpenSpec's: propose, review, apply, archive, reflect, as Lean
`ProcessSkill` values in `LeanSpecProcess`. The loop in Lean, on lean-agent, is
`lean-agent/examples/SpecLoop.lean`.

## Background and naming

lean-spec is inspired by [OpenSpec](https://github.com/Fission-AI/OpenSpec), a
spec-driven development framework for AI coding assistants. We follow its workflow:
propose a change, apply it, then accept it. OpenSpec keeps specs in Markdown.
lean-spec keeps them as Lean propositions, so the checks on them are kernel-checked
proofs.

The name clashes with
[`paulch42/lean-spec`](https://github.com/paulch42/lean-spec), "Program Specification
in Lean 4", a tutorial on using Lean to specify *what* a program must achieve, with
worked examples. The two projects are unrelated and have different goals. That one
teaches formal specification in Lean. This one is a toolkit for keeping a product's
requirements, and an agent's changes to them, as Lean propositions with proofs.

## Why Lean, not Markdown

Until 1.x, requirements were strings (`shall`, given/when/then) and the proofs
showed only that the strings were not empty. 2.0 checks the claim itself.

- **The claim is a `Prop`.** "From light, the toggle gives dark" is
  `∀ s, S.mode s = .light → S.mode (S.toggle s) = .dark`, not a sentence.
- **Evidence is a theorem.** The kernel checks it; the requirement it proves is
  read off its type, so it cannot be attached to the wrong one.
- **Counter-models.** A `@[refutes]` theorem `¬ R bad` shows the `Prop` rules
  something out, so it is not vacuous.
- **People sign what code cannot prove.** A judgement ("the dark palette reads
  clearly") is a `@[sign_off who "digest"]` axiom. When the requirement changes,
  its digest changes and the sign-off goes stale.

## Writing a requirement

```lean
import LeanSpec.Logic.Core
open LeanSpec.Logic

namespace MyApp

inductive Mode | light | dark

def flip : Mode → Mode
  | .light => .dark
  | .dark  => .light

structure Sig where
  State  : Type
  mode   : State → Mode
  toggle : State → State

/-- From light, the toggle gives dark. -/
@[requirement must]
def switchesToDark (S : Sig) : Prop :=
  ∀ s, S.mode s = .light → S.mode (S.toggle s) = .dark

@[shipped] def impl : Sig := ⟨Mode, id, flip⟩

@[satisfies] theorem impl_switchesToDark : switchesToDark impl := by
  intro s h; cases s <;> simp_all [impl, flip]

def frozen : Sig := ⟨Mode, id, id⟩

@[refutes] theorem frozen_fails : ¬ switchesToDark frozen := by
  intro h; cases h .light rfl

spec_statement statement for MyApp

end MyApp
```

- `@[requirement must|should]` on `def R : Sig → Prop`. `must` blocks the mark
  while below its bar; `should` is listed and never blocks.
- `@[requirement must proved]` sets the bar: `tested` (every example passes),
  `evidenced` (tested, plus a sorry-free general `@[evidence]` theorem, or a
  witness) or `proved` (a sorry-free `@[satisfies]` theorem about the `@[shipped]`
  product). `spec_bar evidenced` sets the spec's default; without either, a
  requirement over `IOSig` is held to `tested` and any other to `proved`.
- `@[satisfies]` on `theorem t : R impl` (or `… → R impl`).
- `@[refutes]` on `theorem t : ¬ R bad`.
- `@[shipped]` on the `def` that is the product, not a model of it.
- `@[sign_off who "digest"]` on `axiom a : SignOff R impl`; `#requirement_digest R`
  prints the digest to quote.

`spec_statement name for Ns` collects every requirement under `Ns` into a
`Statement`. A row is `open` until it has a witness with no `sorry`, no
non-standard axiom and no missing sign-off; a closed row says how far its evidence
reaches: `proved`, `model` (proved of a model, not the shipped code) or `signed`.
Each row carries its bar and whether the kernel's side meets it; `model` meets
`evidenced` and not `proved`, `vacuous` is reported at every bar. The mark names the
weakest bar it rests on: **lean-spec-verified at tested**, **at evidenced** or **at
proved**, when every `must` row meets its bar. `report` keeps a row open while one
of its examples fails, whatever the kernel proved of a model, and a row below its
bar is the divergence a person reads, works further or accepts with a sign-off.
`Statement.render` prints it one field per line. The digest is a fingerprint, not
a signature; commit the statement next to the spec so the commit binds it.

Worked examples: [`LeanSpec/Logic/Demo/Theme.lean`](LeanSpec/Logic/Demo/Theme.lean)
and [`TempConverter.lean`](LeanSpec/Logic/Demo/TempConverter.lean).
[`Hydrology.lean`](LeanSpec/Logic/Demo/Hydrology.lean) is the pattern for a domain
vocabulary: quantities indexed by their unit, three `@[grind]` predicates, requirements
written in them, and `grind` for every proof and counter-model.

## Read-back (proposed)

A docstring is a label, never the claim, and nothing yet checks that the two agree:
`/-- Returns the larger of a and b. -/` over a `Prop` that says only `result ≥ a`
builds, proves and earns the mark. A read-back is the check for that: a reader who is
not the author restates the `Prop` in plain words without seeing the label, a judge
compares the restatement with the label, and the verdict is recorded against the
requirement's digest and the label it was compared with.

[`LeanSpec/Spec/ReadBack.lean`](LeanSpec/Spec/ReadBack.lean) proposes it as a spec of
the library, twelve requirements with a model and a counter-model for each:

- the reader sees the claim and never the label, and the author's own read does not count;
- a read-back goes stale when the `Prop`, an example or the label changes;
- one dispute disputes the label, and agreeing reads do not outvote it;
- the verdict is a model's opinion: it never closes a row and never blocks the mark;
- a label that is `disputed`, or `unread`, is printed on the row at every bar, as
  `vacuous` is, for a person to read.

Phase: propose. `Logic.Core` does not carry it yet, so every row is `model` and the
statement withholds the mark; `lake exe lean-spec-logic-statement` prints it. The idea
is claimcheck's (Graciolli and Amin), which LemmaScript runs on every contract line.

## Black-box programs

A Python or C++ program is an `IOSig` (`run : Json → Json`). A requirement about it
is `Req.holds [examples]`, which holds at the listed points, or `IOReq pre post`,
which holds for every input `pre` accepts. Examples are the tests:

```lean
import LeanSpec
open LeanSpec.Core Lean

/-- add two numbers -/
@[requirement must] def add : IOSig → Prop := Req.holds [
  ex "basic" (json% {"op": "add", "xs": [1, 2]}) (json% {"result": 3})]

@[example add] def add_neg : Ex := ex "neg" (json% {"op": "add", "xs": [-1, 1]}) (json% {"result": 0})

@[evidence add] theorem addInts_comm (a b : Int) : a + b = b + a := by omega
```

A user-level requirement is `@[requirement must user]`. A theorem
`(h1 : R1 S) (h2 : R2 S) : U S` tagged `@[refines]` records that `R1` and `R2`
refine `U`; the statement closes `U` once both are closed. `lake exe spec report
./run` merges the statement with a test run, one JSON line per requirement, and a
row the kernel left open is `tested` when every example passes.
[`LeanSpec/Logic/Demo/Lru.lean`](LeanSpec/Logic/Demo/Lru.lean) carries the whole chain.

A workspace's `SpecMain.lean` is `def main (args : List String) : IO UInt32 :=
LeanSpec.Core.cli spec% statement% args`; `lake exe spec help` is the manual,
`check` lists every structural problem, `test ./run` runs the examples against the
program, `statement` prints what the kernel checked, `report ./run` says per row
whether it meets its bar. `@[evidence R]` links a theorem about the product's
functions to the requirement it supports, by name; only a `@[satisfies]` theorem of
type `R impl` closes a row. A theorem with `sorry` under `@[evidence]` or
`@[refutes]` is a sketch: listed, never counted, never a build error. On the Lean
target the theorems live in `Evidence.lean`, apart from the program, so a proof
never stops `./build`, `./test.sh` or `./next`; `check`, `statement` and `report`
build it. The bench in `bench/` measures this surface against Markdown
(`docs/lean-spec-3-plan.md`, section 3).

## Process skills

`LeanSpecProcess` ships the loop as Lean `ProcessSkill` values
(`LeanSpec.Workflow.catalog`): the phases propose, apply, archive and reflect; the
referee's gates (`check` before review, `./next` only on passing tests, `report`
before archive, sign-off only by a person); and the builder and reviewer roles as
the skillsets `spec-builder` and `spec-reviewer` beside `spec-change`. A reviewer's
`Finding` (`LeanSpec/Finding.lean`) becomes a `Reflection` with the run as
provenance. `LeanSpecKb` is the knowledge-base kernel and the agent Wiki. Neither
holds requirements.

## Validate

```sh
lake build                                        # LeanSpec, LeanSpecProcess, LeanSpecKb
lake build LeanSpecSigned                         # Theme demo (sign-off axiom) and Logic tests (sorry)
lake build lean-spec lean-spec-logic-statement    # the two executables
lake test
lake env lean bench/Findings.lean                 # the bench's typed findings
python3 bench/smoke.py                            # the referee on a known workspace per arm, no model
lake check --paranoid                             # Linux only; see below
```

There is no `native_decide` in lean-spec: every proof, including those on concrete
literals, is checked by the Lean kernel (`decide +kernel`). Under Lean 4.35.0,
`lake check --paranoid` accepts the development, sandboxed, with all six bundled
checkers, including the verified kernels con-leche and con-ron. CI runs it on every
merge request, on `main` and on tags.

`lake check` sandboxes the build with `bwrap`, so it needs Linux user namespaces. In
Docker that means `--privileged`; on Ubuntu 24.04 it means lifting AppArmor's
`kernel.apparmor_restrict_unprivileged_userns`. Keep the Lean toolchain outside the
project directory, or `lake check` stalls at "Resolving dependencies".
[`docs/lake-check-paranoid-report.md`](docs/lake-check-paranoid-report.md) records
what the checkers found, why, and how the CI job is set up.

## Layout

- `LeanSpec/Core/` — `Ex`, `IOSig`, `Req.holds`, `IOReq`, the JSON runner, structural checks and the `spec` CLI.
- `LeanSpec/Logic/Core.lean` — requirements as `Prop`s: the attributes, gaps, `spec_statement`, `spec%`.
- `bench/` — the Markdown-vs-Lean benchmark: harness, tasks, scored results, typed findings; results in `docs/spec-drift.md`.
- `LeanSpec/Spec/` — changes to lean-spec proposed as specs of the library: `Target`, `Layering`, `ReadBack`, `Reuse`.
- `LeanSpec/Logic/Demo/` — worked examples; `LeanSpec/Logic/Tests.lean` — attribute and gap tests.
- `LeanSpec/ProcessSkill.lean`, `Skillset.lean`, `Workflow/` — process skills and the `spec-change` skillset.
- `LeanSpec/Validated.lean` — `NonBlank`, dotted ids, `NonEmptyArray` with proofs.
- `LeanSpec/Kb.lean`, `Wiki.lean`, `WikiAccess.lean` — knowledge-base kernel and agent Wiki.

## Notes (Lean 4.35)

- After `module`, no doc comment before `import`.
- Write decidable predicates over `List` (`s.toList.any …`, `arr.toList.all …`), not
  `String.any`/`splitOn` or `Array.all`/`any`. The kernel cannot evaluate the latter,
  so `decide +kernel` would get stuck. Mark definitions that other modules' proofs
  unfold `@[expose]`.
- Cross-file `#guard` needs `public meta import` of the module defining the checker.
- `LeanSpec` (`Core` and `Logic`) is plain `import Lean`, not the module system; the
  module-system layers are their own libraries, `LeanSpecProcess` and `LeanSpecKb`,
  each with a root module of that name.

## Public release

A history-free public snapshot is published as
[`bevisera/open-lean-spec`](https://gitlab.com/bevisera/open-lean-spec), with a
read-only [GitHub mirror](https://github.com/Bevisera-AS/open-lean-spec).

## License

Copyright 2026 Bevisera AS. Licensed under the [Apache License, Version 2.0](LICENSE)
— see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). Release history is in
[`CHANGELOG.md`](CHANGELOG.md).
