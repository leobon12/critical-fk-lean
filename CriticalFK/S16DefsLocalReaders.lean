import CriticalFK.S16DefsReaders
import CriticalFK.S01DefsLocal

/-! Concrete local readouts of S01's fields and chaos. These definitions do not
introduce a second field law or a second critical chaos. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S16

def unitWindow : Window := win (Metric.ball (0 : ℂ) 1)

/-- Scalar zoom minus the actual circle average; no Q log scale term. -/
def zoomReader (h : PlaneField) (η : ℝ) (x : ℂ) : Fld unitWindow :=
  MoT.S03F1.comp unitWindow (fun z => x + (η : ℂ) * z)
    (shift h (-quantumCircle h x η))

def unitMass (h : Fld unitWindow) : ℝ :=
  (S01.criticalChaos h (Metric.ball (0 : ℂ) (1/4))).toReal

/-- Actual-height local absolute continuity, including local measure identity.
Events and charts are fixed and countable. The uncovered set may depend on H
but must be finite; its location need not be observable from μ. -/
def GlobalReaderInput (P : Measure ST2.HMinusOne)
    (μ : ST2.HMinusOne → Measure ℂ) : Prop :=
  Measurable μ ∧ ∃ (V : ℕ → Window) (ordinary : ℕ → Set ST2.HMinusOne),
    (∀ n, MeasurableSet (ordinary n) ∧
      Measurable (fun H : ST2.HMinusOne => restrictField (V n) (ST2.localField 2 H)) ∧
      S01.LocalAC (V n) ((P.restrict (ordinary n)).map
        (fun H => restrictField (V n) (ST2.localField 2 H))) ∧
      ∀ᵐ H ∂P.restrict (ordinary n),
        (μ H).restrict (points (V n)) = S01.criticalChaos
          (restrictField (V n) (ST2.localField 2 H))) ∧
    ∀ᵐ H ∂P, (univ \ ⋃ n, if H ∈ ordinary n then points (V n) else ∅).Finite

example (h : PlaneField) (η : ℝ) (x : ℂ) :
    zoomReader h η x = MoT.S03F1.comp unitWindow (fun z => x + (η : ℂ) * z)
      (shift h (-quantumCircle h x η)) := rfl
example (P : Measure ST2.HMinusOne) (μ : ST2.HMinusOne → Measure ℂ)
    (h : GlobalReaderInput P μ) : Measurable μ := h.1
end CriticalFK.S16
