import LeanSpec.Logic.Core

/-!
# Read-back: the label against the claim, as a spec of lean-spec

A requirement's docstring is a label, never the claim; nothing checks that the two
agree. `/-- Returns the larger of a and b. -/` over a `Prop` that says only
`result ≥ a` builds, proves and earns the mark. A read-back is the check for that
gap: a reader who is not the author restates the claim in plain words without seeing
the label, a judge compares the restatement with the label, and the verdict is
recorded against the requirement's digest and the label it was compared with.

`Sig` is what `LeanSpec.Logic.Core` would expose about read-backs; the requirements
are `Prop`s over it; ten wrong designs are counter-models; `proposal` is a model that
satisfies every row.

The verdict is a model's opinion. It is never evidence, it never closes a row and it
never blocks the mark: a requirement whose label is disputed, or that nobody has
read back, is reported at every bar, as `vacuous` is, and a person reads it. A
dispute cannot be outvoted by more reads; it goes away when the label or the claim
changes, and then every earlier read is stale.

Phase: propose. The product is the library itself, a Lean value, so the bar is
`proved`; until `Logic.Core` carries a `@[shipped]` read-back, every row is `model`
and the statement says so.
-/

namespace LeanSpec.Spec.ReadBack

open LeanSpec.Logic

spec_bar proved

/-- A requirement as a read-back sees it. -/
structure Req where
  /-- The docstring. -/
  label  : String
  /-- The `Prop` and its attached examples, as printed. -/
  claim  : String
  /-- `#requirement_digest`: moves when the claim or an example moves. -/
  digest : String
  /-- Who wrote the requirement. -/
  author : String
  deriving DecidableEq, Repr

inductive Verdict where
  /-- The restatement says what the label says. -/
  | agrees
  /-- It does not: the label claims more, less or something else. -/
  | disputed
  deriving DecidableEq, Repr

/-- One read-back, as recorded. -/
structure Record where
  /-- The digest of the requirement that was read. -/
  digest : String
  /-- The label the restatement was compared with. -/
  label  : String
  reader : String
  /-- The claim in the reader's words. -/
  restatement : String
  verdict : Verdict
  deriving DecidableEq, Repr

/-- What the statement says of a requirement's label. -/
inductive State where
  /-- No current read-back by anyone but the author. -/
  | unread
  /-- A current, independent read-back disputes the label. -/
  | disputed
  /-- Every current, independent read-back agrees, and there is one. -/
  | agreed
  deriving DecidableEq, Repr

/-- What the library exposes about read-backs. -/
structure Sig where
  /-- What the reader is given to restate. -/
  readerSees : Req → String
  /-- The record counts for this requirement as it now stands. -/
  admits : Req → Record → Bool
  state  : Req → List Record → State
  /-- The state is printed on the row. -/
  reported : State → Bool
  /-- The state counts towards closing the row. -/
  closes : State → Bool
  /-- The state keeps the kernel's side of the row from meeting the bar. -/
  blocksAt : Bar → State → Bool

/-- The reader does not see the label: changing it changes nothing the reader is given. -/
@[requirement must]
def readerIsBlind (S : Sig) : Prop :=
  ∀ r l, S.readerSees { r with label := l } = S.readerSees r

/-- The reader sees the claim: two different claims are never given as the same text. -/
@[requirement must]
def readerSeesTheClaim (S : Sig) : Prop :=
  ∀ r r', S.readerSees r = S.readerSees r' → r.claim = r'.claim

/-- The author's own read-back does not count. -/
@[requirement must]
def authorDoesNotRead (S : Sig) : Prop :=
  ∀ r rec, rec.reader = r.author → S.admits r rec = false

/-- A read-back goes stale when the claim or the label moves. -/
@[requirement must]
def staleWhenEitherMoves (S : Sig) : Prop :=
  ∀ r rec, S.admits r rec = true → rec.digest = r.digest ∧ rec.label = r.label

/-- A current read-back by anyone but the author counts. -/
@[requirement must]
def currentIndependentCounts (S : Sig) : Prop :=
  ∀ r rec, rec.digest = r.digest → rec.label = r.label → rec.reader ≠ r.author →
    S.admits r rec = true

/-- With no read-back that counts, the label is `unread`, not assumed good. -/
@[requirement must]
def noReadBackIsUnread (S : Sig) : Prop :=
  ∀ r recs, (∀ rec ∈ recs, S.admits r rec = false) → S.state r recs = .unread

/-- One dispute that counts disputes the label; agreeing reads do not outvote it. -/
@[requirement must]
def oneDisputeDisputes (S : Sig) : Prop :=
  ∀ r recs, (∃ rec ∈ recs, S.admits r rec = true ∧ rec.verdict = .disputed) →
    S.state r recs = .disputed

/-- When a read-back counts and every one that counts agrees, the label is `agreed`. -/
@[requirement must]
def allAgreeIsAgreed (S : Sig) : Prop :=
  ∀ r recs, (∃ rec ∈ recs, S.admits r rec = true) →
    (∀ rec ∈ recs, S.admits r rec = true → rec.verdict = .agrees) → S.state r recs = .agreed

/-- A read-back is an opinion, not evidence: no state closes a row. -/
@[requirement must]
def neverCloses (S : Sig) : Prop :=
  ∀ st, S.closes st = false

/-- Nor does one block: a model's dispute does not withhold the mark at any bar. -/
@[requirement must]
def neverBlocks (S : Sig) : Prop :=
  ∀ b st, S.blocksAt b st = false

/-- Whatever is not `agreed` is printed on the row. -/
@[requirement must]
def reportedUnlessAgreed (S : Sig) : Prop :=
  ∀ st, st ≠ .agreed → S.reported st = true

/-- User level: a label that a current, independent reader disputes is shown to whoever
reads the statement. -/
@[requirement must user]
def disputedLabelIsShown (S : Sig) : Prop :=
  ∀ r recs, (∃ rec ∈ recs, S.admits r rec = true ∧ rec.verdict = .disputed) →
    S.reported (S.state r recs) = true

/-- Traceability: a dispute that counts makes the state `disputed`, and that is printed. -/
@[refines]
theorem disputedLabelIsShown_from_system (S : Sig) (h1 : oneDisputeDisputes S)
    (h2 : reportedUnlessAgreed S) : disputedLabelIsShown S := by
  intro r recs h
  rw [h1 r recs h]
  exact h2 .disputed (by decide)

-- ─── The proposal: a model that satisfies every row ───────────────────────────

def admitsP (r : Req) (rec : Record) : Bool :=
  decide (rec.digest = r.digest) && decide (rec.label = r.label) &&
    !decide (rec.reader = r.author)

def stateP (r : Req) (recs : List Record) : State :=
  if recs.any (fun rec => admitsP r rec && decide (rec.verdict = .disputed)) then .disputed
  else if recs.any (admitsP r) then .agreed
  else .unread

def proposal : Sig where
  readerSees r := r.claim
  admits := admitsP
  state := stateP
  reported st := decide (st ≠ .agreed)
  closes _ := false
  blocksAt _ _ := false

@[satisfies] theorem proposal_readerIsBlind : readerIsBlind proposal :=
  fun _ _ => rfl

@[satisfies] theorem proposal_readerSeesTheClaim : readerSeesTheClaim proposal :=
  fun _ _ h => h

@[satisfies] theorem proposal_authorDoesNotRead : authorDoesNotRead proposal := by
  intro r rec h
  simp [proposal, admitsP, h]

@[satisfies] theorem proposal_staleWhenEitherMoves : staleWhenEitherMoves proposal := by
  intro r rec h
  simp [proposal, admitsP] at h
  exact ⟨h.1.1, h.1.2⟩

@[satisfies] theorem proposal_currentIndependentCounts : currentIndependentCounts proposal := by
  intro r rec hd hl hr
  simp [proposal, admitsP, hd, hl, hr]

@[satisfies] theorem proposal_noReadBackIsUnread : noReadBackIsUnread proposal := by
  intro r recs h
  have h' : ∀ rec ∈ recs, admitsP r rec = false := h
  have hnone : recs.any (admitsP r) = false := by
    simpa [List.any_eq_false] using h'
  have hdisp : recs.any (fun rec => admitsP r rec && decide (rec.verdict = .disputed)) = false := by
    rw [List.any_eq_false]
    intro rec hmem
    simp [h' rec hmem]
  show stateP r recs = .unread
  simp [stateP, hnone, hdisp]

@[satisfies] theorem proposal_oneDisputeDisputes : oneDisputeDisputes proposal := by
  intro r recs h
  obtain ⟨rec, hmem, hadm, hv⟩ := h
  have hadm' : admitsP r rec = true := hadm
  have hdisp : recs.any (fun rec => admitsP r rec && decide (rec.verdict = .disputed)) = true := by
    rw [List.any_eq_true]
    exact ⟨rec, hmem, by simp [hadm', hv]⟩
  show stateP r recs = .disputed
  simp [stateP, hdisp]

@[satisfies] theorem proposal_allAgreeIsAgreed : allAgreeIsAgreed proposal := by
  intro r recs hex hall
  obtain ⟨rec, hmem, hadm⟩ := hex
  have hsome : recs.any (admitsP r) = true := by
    rw [List.any_eq_true]
    exact ⟨rec, hmem, hadm⟩
  have hdisp : recs.any (fun rec => admitsP r rec && decide (rec.verdict = .disputed)) = false := by
    rw [List.any_eq_false]
    intro rec' hmem' hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have := hall rec' hmem' hc.1
    rw [hc.2] at this
    cases this
  show stateP r recs = .agreed
  simp [stateP, hsome, hdisp]

@[satisfies] theorem proposal_neverCloses : neverCloses proposal :=
  fun _ => rfl

@[satisfies] theorem proposal_neverBlocks : neverBlocks proposal :=
  fun _ _ => rfl

@[satisfies] theorem proposal_reportedUnlessAgreed : reportedUnlessAgreed proposal := by
  intro st h
  simp [proposal, h]

-- ─── Counter-models ──────────────────────────────────────────────────────────

/-- The reader is shown the label beside the claim, and restates the label. -/
def peeking : Sig := { proposal with readerSees := fun r => r.label ++ " | " ++ r.claim }

/-- The reader is shown nothing of the requirement. -/
def deaf : Sig := { proposal with readerSees := fun _ => "" }

/-- The builder reads back its own requirement. -/
def selfGraded : Sig := { proposal with
  admits := fun r rec => decide (rec.digest = r.digest) && decide (rec.label = r.label) }

/-- A read-back, once given, holds for good. -/
def sticky : Sig := { proposal with admits := fun r rec => !decide (rec.reader = r.author) }

/-- No read-back ever counts. -/
def refuser : Sig := { proposal with admits := fun _ _ => false }

/-- A label nobody has read back is taken as good. -/
def assumedRead : Sig := { proposal with
  state := fun r recs => match stateP r recs with
    | .unread => .agreed
    | st => st }

/-- A dispute is outvoted by any agreeing read. -/
def lenient : Sig := { proposal with
  state := fun r recs => if recs.any (admitsP r) then .agreed else .unread }

/-- No number of agreeing reads is enough. -/
def suspicious : Sig := { proposal with
  state := fun r recs => match stateP r recs with
    | .agreed => .unread
    | st => st }

/-- An agreeing read-back closes the row, as a theorem would. -/
def asEvidence : Sig := { proposal with closes := fun st => decide (st = .agreed) }

/-- A dispute withholds the mark, so the builder edits the label until the judge gives in. -/
def gatekeeper : Sig := { proposal with blocksAt := fun _ st => decide (st = .disputed) }

/-- Records the verdict and prints nothing. -/
def quiet : Sig := { proposal with reported := fun _ => false }

/-- The post's example: the label says more than the claim. -/
def larger : Req :=
  { label := "Returns the larger of a and b.", claim := "result ≥ a", digest := "d1",
    author := "builder" }

def dispute : Record :=
  { digest := "d1", label := "Returns the larger of a and b.", reader := "reviewer",
    restatement := "Returns a number that is at least a.", verdict := .disputed }

def agreement : Record := { dispute with verdict := .agrees }

@[refutes] theorem peeking_fails : ¬ readerIsBlind peeking := by
  intro h
  exact absurd (h larger "") (by decide)

@[refutes] theorem deaf_fails : ¬ readerSeesTheClaim deaf := by
  intro h
  exact absurd (h larger { larger with claim := "result ≥ b" } rfl) (by decide)

@[refutes] theorem selfGraded_fails : ¬ authorDoesNotRead selfGraded := by
  intro h
  exact absurd (h larger { agreement with reader := "builder" } rfl) (by decide)

@[refutes] theorem sticky_fails : ¬ staleWhenEitherMoves sticky := by
  intro h
  exact absurd (h larger { agreement with digest := "d0" } (by decide)).1 (by decide)

@[refutes] theorem refuser_fails : ¬ currentIndependentCounts refuser := by
  intro h
  exact absurd (h larger agreement rfl rfl (by decide)) (by decide)

@[refutes] theorem assumedRead_fails : ¬ noReadBackIsUnread assumedRead := by
  intro h
  exact absurd (h larger [] (by simp)) (by decide)

@[refutes] theorem lenient_fails : ¬ oneDisputeDisputes lenient := by
  intro h
  exact absurd (h larger [dispute, agreement] ⟨dispute, by simp, by decide, rfl⟩) (by decide)

@[refutes] theorem suspicious_fails : ¬ allAgreeIsAgreed suspicious := by
  intro h
  have hall : ∀ rec ∈ [agreement], suspicious.admits larger rec = true → rec.verdict = .agrees := by
    intro rec hmem _
    simp at hmem
    rw [hmem]
    rfl
  exact absurd (h larger [agreement] ⟨agreement, by simp, by decide⟩ hall) (by decide)

@[refutes] theorem asEvidence_fails : ¬ neverCloses asEvidence := by
  intro h
  exact absurd (h .agreed) (by decide)

@[refutes] theorem gatekeeper_fails : ¬ neverBlocks gatekeeper := by
  intro h
  exact absurd (h .proved .disputed) (by decide)

@[refutes] theorem quiet_fails : ¬ reportedUnlessAgreed quiet := by
  intro h
  exact absurd (h .disputed (by decide)) (by decide)

@[refutes] theorem quiet_fails_user : ¬ disputedLabelIsShown quiet := by
  intro h
  exact absurd (h larger [dispute] ⟨dispute, by simp, by decide, rfl⟩) (by decide)

-- ─── The statement: the review record ────────────────────────────────────────

spec_statement statement for LeanSpec.Spec.ReadBack

-- Propose phase: the proposal is a model, the product does not carry it yet. Every
-- system row is `model`, which meets `evidenced` and not the bar `proved`; the user
-- row is refined from two of them. The mark is withheld, and that is the record.
#guard statement.rows.size == 12
#guard statement.rows.all (·.bar == .proved)
#guard !statement.verified
#guard statement.mark == "none"
#guard statement.rows.all fun r => r.level == .user || r.status == "model"
#guard statement.statusOf ``disputedLabelIsShown == "refined"
#guard statement.rows.all fun r => !r.gaps.any (Gap.blocksAt .evidenced)
#guard statement.rows.all fun r => !r.gaps.contains .vacuous

end LeanSpec.Spec.ReadBack
