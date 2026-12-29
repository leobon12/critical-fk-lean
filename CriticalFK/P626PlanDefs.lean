import CriticalFK.P626MeasureHole
import CriticalFK.P626CellLength
import CriticalFK.P626Weyl
import CriticalFK.P626InverseLengths
import CriticalFK.P626Contact
import CriticalFK.P626Good
import CriticalFK.S49Statements1
import CriticalFK.S49Statements2

/-! Interfaces for the independent remaining parts of P626. These are
predicates, not additional assumptions about the selected length measures. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P626
open S49 ST3

/-- Genuine critical convergence and positive finite diffuse length. -/
def RegularLength {r : ℝ} (h : Fld (ringWin r)) : Prop :=
  BoundaryGood h ∧ 0 < perim 2 h ∧ perim 2 h < ⊤ ∧
    S04.CircleLength (circleLen 2 h) (perim 2 h).toReal

def InnerRegular {W : Window} (h : Fld W) (L : Loop) : Prop :=
  ∀ (p : ℂ) (b : ℂ → ℂ), RingChart 0 (inside L) (flat L.trace) p b →
    RegularLength (chg 2 pWin b h)

def PlaneOuterRegular (h : Fld deletedPlane) (L : Loop) : Prop :=
  ∀ (p : ℂ) (a : ℂ → ℂ),
    RingChart 0 (outside deletedPlane L) (flat L.trace) p a →
      RegularLength (chg 2 pWin a h)

/-- Agreement on the complement of a set null for the inside measure.
No Borelness, countability or outside nullness is silently required. -/
def ContactAgreement (μ ν : Measure ℂ) : Prop :=
  ∃ C : Set ℂ, μ C = 0 ∧ μ.restrict Cᶜ = ν.restrict Cᶜ

def DiskContacts (h : PField) (L : Loop) : Prop :=
  ∀ (p : ℂ) (r : ℝ) (a b : ℂ → ℂ),
    RingChart r (outside pWin L) (flat L.trace) p a →
    RingChart 0 (inside L) (flat L.trace) p b →
    ∀ n, r ≤ radius n → RegularLength (chg 2 pWin b h) →
      BoundaryGood (chg 2 (ringWin (radius n)) a h) →
      ContactAgreement ((circleLen 2 (chg 2 pWin b h)).map b)
        ((circleLen 2 (chg 2 (ringWin (radius n)) a h)).map a)

def PlaneContacts (h : Fld deletedPlane) (L : Loop) : Prop :=
  ∀ (p : ℂ) (a b : ℂ → ℂ),
    RingChart 0 (outside deletedPlane L) (flat L.trace) p a →
    RingChart 0 (inside L) (flat L.trace) p b →
    RegularLength (chg 2 pWin b h) → BoundaryGood (chg 2 pWin a h) →
    ContactAgreement ((circleLen 2 (chg 2 pWin b h)).map b)
      ((circleLen 2 (chg 2 pWin a h)).map a)

def DiskLengthsEqual (h : PField) (L : Loop) : Prop :=
  ∀ (p : ℂ) (r : ℝ) (a b : ℂ → ℂ),
    RingChart r (outside pWin L) (flat L.trace) p a →
    RingChart 0 (inside L) (flat L.trace) p b →
    ∀ n, r ≤ radius n →
      (circleLen 2 (chg 2 pWin b h)).map b =
        (circleLen 2 (chg 2 (ringWin (radius n)) a h)).map a

def PlaneLengthsEqual (h : Fld deletedPlane) (L : Loop) : Prop :=
  ∀ (p : ℂ) (a b : ℂ → ℂ),
    RingChart 0 (outside deletedPlane L) (flat L.trace) p a →
    RingChart 0 (inside L) (flat L.trace) p b →
      (circleLen 2 (chg 2 pWin b h)).map b =
        (circleLen 2 (chg 2 pWin a h)).map a

/-- All finite loops surrounding zero, without any preservation-of-depth
assumption. The geometry is explicit so junk charts impose no conditions. -/
def DiskAE (P : PField → Loop → Prop) : Prop :=
  ∀ l : ℝ, 0 < l → ∀ᵐ x ∂(discLaw 2 l).prod nest,
    ∀ i : Occurrence x.2, (occurrenceLoop i).IsSimple →
      (occurrenceLoop i).trace ⊆ pt '' points pWin →
      S08.surroundsZero (occurrenceLoop i) → P x.1 (occurrenceLoop i)

def PlaneAE (P : Fld deletedPlane → Loop → Prop) : Prop :=
  ∀ᵐ x ∂referenceField.prod whole,
    ∀ i : Occurrence x.2, (occurrenceLoop i).IsSimple →
      pole ∉ (occurrenceLoop i).trace → S08.surroundsZero (occurrenceLoop i) →
        P x.1 (occurrenceLoop i)

/-- A finite exploration has exposed this inside as a good quantum disk.
Only one boundary root is required; changing roots is a separate analytic
job. This asserts no outside length and no cut or product law. -/
def InnerPresentation (h : PField) (L : Loop) : Prop :=
  ∃ (k : HField) (w p : ℂ) (b : ℂ → ℂ),
    w ∈ IGBlueprint.H ∧ P467.Fit k ∧ P468.CriticalBoundaryFull2 k ∧
    RingChart 0 (inside L) (flat L.trace) p b ∧
      chg 2 pWin b h = chg 2 pWin (rootH w) k

end CriticalFK.P626
