# Spec drift: what the bench showed

Spec drift is the spec departing from the truth: the bench runs the agent's own
tests or examples against the reference program (`spec_drift` in `bench/check.py`),
and a run drifts when one of them fails there, typically because the spec invented
behaviour the task never asked for. It is measured for the same brief in two media.
This page holds the results that used to sit at the top of the README; the typed
findings are in `bench/Findings.lean`.

The same brief, tasks and models, with only the medium of the spec changed
(`bench/`, rounds 1 to 4, 148 scored runs):

| model | spec | runs | mean output tokens | runs with no spec drift | hidden cases |
|---|---|---|---|---|---|
| haiku | Markdown | 56 | 46.6k | 9 | 100% |
| haiku | Lean | 68 | 28.8k | 66 | 100% |
| sonnet | Markdown | 12 | 14.0k | 7 | 100% |
| sonnet | Lean | 12 | 9.1k | 11 | 100% |

Round 5 (2026-10-27) repeats the comparison with a value comparator for the
Markdown tests, a third arm `logic` (`IOReq` properties with examples attached) and,
for each arm, a variant with a reviewer agent gating every spec change (`+gate`):

| model | arm | runs | hidden | no spec drift | mean output tokens | mean input tokens | wall s |
|---|---|---|---|---|---|---|---|
| haiku | core | 8 | 8/8 | 8/8 | 14.1k | 280k | 203 |
| haiku | core+gate | 8 | 8/8 | 8/8 | 34.3k | 622k | 269 |
| haiku | logic | 8 | 8/8 | 8/8 | 30.2k | 699k | 277 |
| haiku | logic+gate | 8 | 8/8 | 6/8 | 78.5k | 1747k | 478 |
| haiku | md | 8 | 8/8 | 6/8 | 26.4k | 393k | 135 |
| haiku | md+gate | 8 | 8/8 | 8/8 | 50.0k | 908k | 308 |
| sonnet | core | 8 | 8/8 | 8/8 | 4.0k | 74k | 80 |
| sonnet | core+gate | 8 | 8/8 | 8/8 | 10.0k | 238k | 197 |
| sonnet | logic | 8 | 8/8 | 8/8 | 4.8k | 112k | 90 |
| sonnet | logic+gate | 8 | 8/8 | 8/8 | 12.8k | 293k | 222 |
| sonnet | md | 8 | 8/8 | 8/8 | 5.6k | 79k | 76 |
| sonnet | md+gate | 8 | 8/8 | 8/8 | 13.3k | 292k | 205 |

What holds across both rounds: an agent that writes the spec as Lean declarations
with examples builds the same program with fewer output tokens (about half on
Haiku, 70% on Sonnet). What round 5 corrected: most of the Markdown drift in rounds
1 to 4 was the harness comparing JSON as text; with a value comparator Markdown
drifts in 2 of 16 runs, Lean in 0 of 32 without the gate. The property surface
costs more tokens than the example surface without a correctness gain, so
`Req.holds` stays the default for black-box programs; the reviewer gate removes
drift only on Haiku Markdown and roughly doubles tokens, so it is an option, not
the default loop. The decisions and the typed findings are in
`docs/lean-spec-3-plan.md`, step 8, and `bench/Findings.lean`.
No run in either round wrote a theorem: every Lean-arm row closed in `report` as
`tested`, and none earned the mark below. What the bench measured is the example
discipline; the kernel evidence is a separate claim with its own gaps. The first
Lean-target runs on a weaker model (glm-5.3-flash, glm-5.2) had correct programs and
never finished, because a proof that would not close sat in the program's build;
that is what the bar, the sketches and `Evidence.lean` answer, and round 6
measures it.
