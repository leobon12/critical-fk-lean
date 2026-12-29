import CriticalFK.S06DefsEstimates
import CriticalFK.S04DefsMarks
import Mathlib.Probability.Kernel.Basic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.S06
open CriticalFK.S04

/-- Closed prime-circle arcs, including the empty arc and the full circle. -/
def CircleArc (A : Set ℂ) : Prop :=
  ∃ b ∈ boundaryCircle, ∃ t ∈ Icc (0 : ℝ) 1, A = closure (initialArc b t)
def ShortArc (ν : Measure ℂ) (δ : ℝ) (A : Set ℂ) : Prop :=
  CircleArc A ∧ ν A ≤ ENNReal.ofReal δ * ν univ
/-- Either cyclic orientation incident to the given length-typical anchor. -/
def IncidentArc (ν : Measure ℂ) (b : ℂ) (δ : ℝ) (A : Set ℂ) : Prop :=
  ShortArc ν δ A ∧
    ((∃ t ∈ Icc (0 : ℝ) 1, A = closure (initialArc b t)) ∨
      ∃ a ∈ boundaryCircle, A = closure (initialArc a (turn a b)))

/-- Uniform over bounded conformal embeddings, including ones dependent on the field.
The cost is the derivative-weighted child proxy. U4.6-pullback identifies it
with actual parent path length under the qualifying cutting laws. -/
def ImageBound (γ : ℝ) (h : StripField) (A : Set ℂ) (T : ℝ≥0∞) : Prop :=
  ∀ F : ℂ → ℂ, Conf F dWin dWin → ContinuousOn F (Metric.closedBall 0 1) →
    NetworkBound (points dWin) (unitProxy γ h)
      (fun z => ENNReal.ofReal (‖deriv F z‖ ^ chargeWeight γ)) F (F '' A) T

/-- Raw coupling data only. The law/conformality qualifications are separate predicates.
A continuous map on the closed disk may be extended by radial retraction to C(ℂ,ℂ);
only its values on the closed disk are ever tested. -/
structure ChartCoupling (E Ω : Type) [MeasurableSpace E] [MeasurableSpace Ω] where
  geometryLaw : Measure E
  fieldLaw : Measure Ω
  parent : Ω → DiskState
  child : E × Ω → DiskState
  canonical : E → ℂ → ℂ
  reembed : E × Ω → ℂ → ℂ
  closedMap : E × Ω → C(ℂ, ℂ)

/-- Exactly the independent-geometry/qualifying-marginal interface, not an assertion
that arbitrary field-dependent subdomains have disk laws. -/
def QualifiedEmbedding {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]
    (γ p s : ℝ) (c : ChartCoupling E Ω) : Prop :=
  IsProbabilityMeasure c.geometryLaw ∧ IsProbabilityMeasure c.fieldLaw ∧
  Measurable c.parent ∧ Measurable c.child ∧ Measurable c.closedMap ∧
  c.fieldLaw.map c.parent = diskLaw γ p ∧
  (c.geometryLaw.prod c.fieldLaw).map c.child = diskLaw γ s ∧
  (∀ e, Conf (c.canonical e) quantumStrip dWin) ∧
  (∀ z, Measurable (fun e => c.canonical e z)) ∧
  (∀ z, Measurable (fun ω => c.reembed ω z)) ∧
  ∀ᵐ ω ∂c.geometryLaw.prod c.fieldLaw,
    ConfOnto (c.reembed ω) quantumStrip quantumStrip ∧
    (∀ z ∈ points quantumStrip,
      c.closedMap ω (compactify z) = c.canonical ω.1 (c.reembed ω z)) ∧
    (c.child ω).1 = chg γ quantumStrip (c.canonical ω.1 ∘ c.reembed ω)
      (chg γ dWin (fun z => Complex.log (uncayley z)) (c.parent ω.2).1)

/-- Raw-data witness: no probability law or geometric theorem is a record field. -/
def emptyCoupling : ChartCoupling Unit Unit where
  geometryLaw := 0
  fieldLaw := 0
  parent := fun _ => (0, 0, 0)
  child := fun _ => (0, 0, 0)
  canonical := fun _ _ => 0
  reembed := fun _ _ => 0
  closedMap := fun _ => ContinuousMap.const ℂ 0

example : emptyCoupling.geometryLaw = 0 := rfl
example (ν : Measure ℂ) (δ : ℝ) (A : Set ℂ) (h : ShortArc ν δ A) : CircleArc A := h.1
example (γ : ℝ) (h : StripField) (A : Set ℂ) (T T' : ℝ≥0∞)
    (hT : T ≤ T') (H : ImageBound γ h A T) : ImageBound γ h A T' := by
  intro F hF hFc
  exact fun n a ha ε hε => by
    obtain ⟨v, hv, p, hp⟩ := H F hF hFc n a ha ε hε
    exact ⟨v, hv, p, fun i => ⟨(hp i).1, (hp i).2.1,
      (hp i).2.2.trans (add_le_add hT le_rfl)⟩⟩
end CriticalFK.S06
