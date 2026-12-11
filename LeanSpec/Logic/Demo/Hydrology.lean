import LeanSpec.Logic.Core

/-!
# Hydrology: a worked domain

The pattern to copy when a spec needs a domain vocabulary. Types carry the shape
(a quantity is indexed by its unit, so millimetres and degrees do not mix); the
vocabulary is three `@[grind]` predicates; requirements use the vocabulary only;
`grind` writes the proofs. Behaviour stays a `Prop` over `Sig`, so a wrong design
is still a value and can be refuted.
-/

namespace LeanSpec.Logic.Demo.Hydrology

open LeanSpec.Logic

-- ─── Shape ───────────────────────────────────────────────────────────────────

inductive Dim where
  | mm
  | degC

/-- A quantity in the unit `u`. -/
structure Qty (u : Dim) where
  val : Rat

structure Forcing where
  precip : Qty .mm
  temp   : Qty .degC

/-- The design: one time step of a catchment, from the forcing and the storage. -/
structure Sig where
  discharge : Forcing → Qty .mm → Qty .mm
  storage   : Forcing → Qty .mm → Qty .mm

-- ─── Vocabulary ──────────────────────────────────────────────────────────────

@[grind] def Frozen (f : Forcing) : Prop := f.temp.val ≤ 0

@[grind] def NonNeg (q : Qty .mm) : Prop := 0 ≤ q.val

/-- Storage `s` and precipitation `p` leave as discharge `q` or stay as `s'`. -/
@[grind] def Balanced (p s q s' : Qty .mm) : Prop := s'.val + q.val = s.val + p.val

-- Each predicate holds somewhere and fails somewhere.
example : Frozen ⟨⟨0⟩, ⟨-1⟩⟩ ∧ ¬ Frozen ⟨⟨0⟩, ⟨1⟩⟩ := by grind
example : NonNeg ⟨1⟩ ∧ ¬ NonNeg ⟨-1⟩ := by grind
example : Balanced ⟨1⟩ ⟨2⟩ ⟨3⟩ ⟨0⟩ ∧ ¬ Balanced ⟨1⟩ ⟨2⟩ ⟨3⟩ ⟨1⟩ := by grind

-- ─── Requirements ────────────────────────────────────────────────────────────

/-- No water is made or lost in a step. -/
@[requirement must]
def conservesWater (S : Sig) : Prop :=
  ∀ f s, Balanced f.precip s (S.discharge f s) (S.storage f s)

/-- Discharge is never negative. -/
@[requirement must]
def dischargeNonNeg (S : Sig) : Prop :=
  ∀ f s, NonNeg s → NonNeg (S.discharge f s)

/-- A frozen catchment gives no discharge. -/
@[requirement must]
def frozenHoldsWater (S : Sig) : Prop :=
  ∀ f s, Frozen f → S.discharge f s = ⟨0⟩

-- ─── Implementation ──────────────────────────────────────────────────────────

/-- A linear reservoir: half the storage leaves each step, none when frozen. -/
abbrev outflow (f : Forcing) (s : Qty .mm) : Qty .mm :=
  if f.temp.val ≤ 0 then ⟨0⟩ else ⟨s.val / 2⟩

@[shipped, reducible]
def bucket : Sig where
  discharge := outflow
  storage f s := ⟨s.val + f.precip.val - (outflow f s).val⟩

@[satisfies] theorem bucket_conservesWater : conservesWater bucket := by
  intro f s; grind

@[satisfies] theorem bucket_dischargeNonNeg : dischargeNonNeg bucket := by
  intro f s; grind

@[satisfies] theorem bucket_frozenHoldsWater : frozenHoldsWater bucket := by
  intro f s; grind

-- ─── Counter-models ──────────────────────────────────────────────────────────

/-- Rain never reaches the storage. -/
@[grind] def leaky : Sig := { bucket with storage := fun _ s => s }

/-- A fixed demand is drawn even from an empty catchment. -/
@[grind] def overdrawn : Sig := { bucket with discharge := fun _ s => ⟨s.val - 1⟩ }

/-- Ignores temperature. -/
@[grind] def thawed : Sig := { bucket with discharge := fun _ s => ⟨s.val / 2⟩ }

@[refutes] theorem leaky_fails : ¬ conservesWater leaky := by
  intro h; have := h ⟨⟨1⟩, ⟨-1⟩⟩ ⟨0⟩; grind

@[refutes] theorem overdrawn_fails : ¬ dischargeNonNeg overdrawn := by
  intro h; have := h ⟨⟨0⟩, ⟨1⟩⟩ ⟨0⟩; grind

@[refutes] theorem thawed_fails : ¬ frozenHoldsWater thawed := by
  intro h; have := h ⟨⟨0⟩, ⟨-1⟩⟩ ⟨2⟩; grind

spec_statement statement for LeanSpec.Logic.Demo.Hydrology

#guard statement.verified
#guard statement.rows.all (·.gaps.isEmpty)
#guard statement.rows.all (·.status == "proved")

end LeanSpec.Logic.Demo.Hydrology
