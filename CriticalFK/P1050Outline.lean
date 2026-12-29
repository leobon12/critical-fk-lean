import CriticalFK.P890Plan
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1050
open S49 ST3 P719 P890

/-- The marked failures are bounded by the odd-cell perimeter squares. -/
def CellEstimate : Prop := E2_reach →
  ∀ (R : Reader) (P : PField → Loop → Prop),
  RoundLaw R → Propagates R P → FailureLaws R P →
  ∀ n a b, 0 < a → a < b →
  (∀ m < n, Vanishes P m a b) →
  ∀ C : ℝ≥0∞, C ≠ ⊤ → Bound P n a b C →
  ∀ f : ℝ → ℝ≥0∞, Measurable f →
    (∫⁻ p, f (total p.1.1) *
      (failure P n a b).indicator (fun _ => 1) (view R p) ∂markedLaw) ≤
    C * ∫⁻ x, f (total x.1) * zeroSquares x ∂S44.duoLaw

/-- Convert the whole-perimeter test in Contracts to a real-perimeter test. -/
def WeightEstimate : Prop := ∀ (R : Reader), RoundLaw R →
  ∀ q : ℝ, Contracts q → ∀ C : ℝ≥0∞, C ≠ ⊤ →
  ∀ f : ℝ → ℝ≥0∞, Measurable f →
    C * (∫⁻ x, f (total x.1) * zeroSquares x ∂S44.duoLaw) ≤
    ∫⁻ l in Ioi (0 : ℝ), (ENNReal.ofReal (1-q) * C) * (f l * ENNReal.ofReal l)

/-- All measurable perimeter tests detect the desired almost-everywhere bound. -/
def DetectEstimate : Prop := ∀ (B : ℝ → ℝ≥0∞) (D : ℝ≥0∞),
  AEMeasurable B (volume.restrict (Ioi (0 : ℝ))) →
  (∀ f : ℝ → ℝ≥0∞, Measurable f →
    (∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ * (f l * B l)) ≤
    ∫⁻ l in Ioi (0 : ℝ), D * (f l * ENNReal.ofReal l)) →
  ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), B l ≤ D * ENNReal.ofReal (l ^ 2)

theorem Gap2_outline (hc : CellEstimate) (hw : WeightEstimate) (hd : DetectEstimate) :
    P890.Gap2 := by
  intro reach R P law prop ext q hq hq1 contracts n a b ha hab ih C hC hB
  apply hd _ _ (ext.mass_meas n a b ha hab)
  intro f hf
  rw [← ext.root n a b ha hab f hf]
  exact (hc reach R P law prop ext n a b ha hab ih C hC hB f hf).trans
    (hw R law q contracts C hC f hf)

end CriticalFK.P1050
#print axioms CriticalFK.P1050.Gap2_outline
