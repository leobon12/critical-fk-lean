import CriticalFK.P719Good

/-! Separate interfaces for one-round laws, loop geometry, and exhaustion.
No interface uses an outside length, a cut law, or E2_deep. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P719
open S49 ST3

def view (R : Reader) (p : MDuo) : Core :=
  discView p.2 (p.1.1, R.disk p.1)

def total (h : HField) : ℝ :=
  (S41.sideLens 2 h).1 + (S41.sideLens 2 h).2

/-- The root and cell tests needed for an iteration of the square bound.
The null-set clause concerns the *unmarked* cell perimeters and prevents
an exceptional perimeter in an almost-everywhere bound being selected. -/
structure RoundLaw (R : Reader) : Prop where
  mview : AEMeasurable (view R) markedLaw
  outer : ∀ Φ : ℝ × Core → ℝ≥0∞, Measurable Φ →
    ∫⁻ p, Φ (total p.1.1, view R p) ∂markedLaw =
      ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ *
        ∫⁻ y, Φ (l, y) ∂coreLaw l
  whole : ∀ f : ℝ → ℝ≥0∞, Measurable f →
    ∫⁻ x, f (total x.1) * wholeLen x ^ 2 ∂S44.duoLaw =
      ∫⁻ l in Ioi (0 : ℝ), f l * ENNReal.ofReal l
  lengths : ∀ᵐ x ∂S44.duoLaw,
    wholeLen x = ENNReal.ofReal (total x.1) ∧ 0 < total x.1 ∧
    ∀ s σ v, S44.cell s x σ = some v →
      wholeLen v.duo = ENNReal.ofReal (total v.duo.1) ∧ 0 < total v.duo.1
  mcell : ∀ (s : Side) (σ : List ℕ), σ ≠ [] →
    NullMeasurableSet (At s σ) markedLaw ∧
      AEMeasurable (fun p => view R (content s σ p))
        (markedLaw.restrict (At s σ))
  cells : ∀ (s : Side) (σ : List ℕ), σ ≠ [] →
    ∀ Φ : ℝ × Core → ℝ≥0∞, Measurable Φ →
      ∫⁻ p in At s σ, Φ (total p.1.1, view R (content s σ p)) ∂markedLaw =
        ∫⁻ x, (S44.cell s x σ).elim 0 (fun v =>
          ∫⁻ y, Φ (total x.1, y) ∂coreLaw (total v.duo.1)) ∂S44.duoLaw
  null_lengths : ∀ N : Set ℝ, MeasurableSet N → volume N = 0 →
    ∀ᵐ x ∂S44.duoLaw, ∀ s σ v, S44.cell s x σ = some v → total v.duo.1 ∉ N

/-- Exactly the loop conditions in P626.DiskAE. -/
def Eligible (y : Core) (i : Occurrence y.2) : Prop :=
  (occurrenceLoop i).IsSimple ∧
    (occurrenceLoop i).trace ⊆ pt '' points pWin ∧
      S08.surroundsZero (occurrenceLoop i)

def loopArea (y : Core) (L : Loop) : ℝ≥0∞ :=
  S41.area 2 y.1 (inside L)

/-- Finite nesting and positive area are needed for the truncation argument.
They are asserted only for the loops actually quantified over by the target. -/
def CoreGeometry : Prop := ∀ l : ℝ, 0 < l → ∀ᵐ y ∂coreLaw l,
  ∀ i : Occurrence y.2, Eligible y i →
    depth y.2 (occurrenceLoop i) ≠ ⊤ ∧ 0 < loopArea y (occurrenceLoop i)

/-- The one-round alternative for any candidate loop property P.
An even cell either exposes the loop, or strictly lowers its depth.
An odd cell preserves an unexposed loop. Both alternatives use the actual
area and the same inner field; no assertion about outside length occurs. -/
def Propagates (R : Reader) (P : PField → Loop → Prop) : Prop :=
  ∀ᵐ p ∂markedLaw, ∀ s σ, p ∈ At s σ →
    let y := view R p
    let z := view R (content s σ p)
    mass 2 z.1 ≤ mass 2 y.1 ∧
    ∀ i : Occurrence y.2, Eligible y i →
      P y.1 (occurrenceLoop i) ∨
      ∃ j : Occurrence z.2, Eligible z j ∧
        depth z.2 (occurrenceLoop j) ≤ depth y.2 (occurrenceLoop i) ∧
        (Even σ.length → depth z.2 (occurrenceLoop j) < depth y.2 (occurrenceLoop i)) ∧
        loopArea z (occurrenceLoop j) = loopArea y (occurrenceLoop i) ∧
        (P z.1 (occurrenceLoop j) → P y.1 (occurrenceLoop i))

/-- A bad loop of bounded depth, with a positive lower area cutoff and
a finite upper cutoff on the entire disk area. -/
def failure (P : PField → Loop → Prop) (n : ℕ) (a b : ℝ) : Set Core :=
  {y | mass 2 y.1 ≤ ENNReal.ofReal b ∧
    ∃ i : Occurrence y.2, Eligible y i ∧
      depth y.2 (occurrenceLoop i) ≤ n ∧
      ENNReal.ofReal a ≤ loopArea y (occurrenceLoop i) ∧
      ¬ P y.1 (occurrenceLoop i)}

/-- Completion measurability, not Borelness, is sufficient for all laws
and mixtures in the argument. Constant shifts allow the final passage
from almost every perimeter to each positive perimeter. -/
structure FailureRegular (P : PField → Loop → Prop) : Prop where
  nullMeasurable : ∀ (n : ℕ) (a b : ℝ), 0 < a → a < b →
    ∀ μ : Measure Core, SFinite μ → NullMeasurableSet (failure P n a b) μ
  shift : ∀ (h : PField) (L : Loop), L.IsSimple →
    L.trace ⊆ pt '' points pWin → S08.surroundsZero L →
    ∀ c : ℝ, P (IGBlueprint.shift h c) L ↔ P h L

end CriticalFK.P719
