import CriticalFK.S16DefsConformal
import CriticalFK.S09DefsComparison
import CriticalFK.ST3CLE

/-! Full occurrence-mark transfer and removal of counting bias. These general
statements retain the joint coupling; no metric convergence is used. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S16

/-- The SAME occurrence matching survives uniform coordinate change. Labels
may include signs, colors, perimeters and side data, without deduplication. -/
def MarkedCoordinateTransfer (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere)
    (m : ST2.Sphere ≃ₜ ST2.Sphere) : Prop :=
  ∀ (Γ : ℕ → ST3.LoopCollection) (Λ : ST3.LoopCollection)
    (ε : ℕ → ℝ) (M : (n : ℕ) → ST3.PartialMatching (Γ n) Λ),
    (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
    (∀ n, (∀ i : (M n).source,
      ST3.dLoop (ST3.occurrenceLoop i.val) (ST3.occurrenceLoop ((M n).equiv i).val) ≤ ε n) ∧
      (∀ i, i ∉ (M n).source → (ST3.occurrenceLoop i).diameter ≤ ε n) ∧
      (∀ i, i ∉ (M n).target → (ST3.occurrenceLoop i).diameter ≤ ε n)) →
    ∀ (Label : Type) (a : (n : ℕ) → ST3.Occurrence (Γ n) → Label)
      (b : ST3.Occurrence Λ → Label),
      (∀ n (i : (M n).source), a n i.val = b ((M n).equiv i).val) →
      ∀ δ > 0, ∀ᶠ n in atTop,
        (∀ i : (M n).source,
          ST3.dLoop ((ST3.occurrenceLoop i.val).map (f n))
            ((ST3.occurrenceLoop ((M n).equiv i).val).map m) ≤ δ ∧
          a n i.val = b ((M n).equiv i).val) ∧
        (∀ i, i ∉ (M n).source → ((ST3.occurrenceLoop i).map (f n)).diameter ≤ δ) ∧
        (∀ i, i ∉ (M n).target → ((ST3.occurrenceLoop i).map m).diameter ≤ δ)

/-- General inverse-Palm-weight transfer on a joint coupling. L¹ convergence
of weights includes the inverse-weight tail exhaustion; positivity alone would
not suffice. Finite observation vectors can be used as X. -/
def WeightedJointTransfer : Prop :=
  ∀ (Ω X : Type) [MeasurableSpace Ω] [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → X) (Z₀ : Ω → X) (w : ℕ → Ω → ℝ) (w₀ : Ω → ℝ),
    (∀ n, Measurable (Z n) ∧ Measurable (w n) ∧ Integrable (w n) P ∧
      ∀ᵐ ω ∂P, 0 ≤ w n ω) → Measurable Z₀ → Measurable w₀ → Integrable w₀ P →
    (∀ᵐ ω ∂P, 0 ≤ w₀ ω ∧ Tendsto (fun n => Z n ω) atTop (𝓝 (Z₀ ω))) →
    Tendsto (fun n => ∫ ω, |w n ω-w₀ ω| ∂P) atTop (𝓝 0) →
      S09.FiniteWeakly
        (fun n => (P.withDensity (fun ω => ENNReal.ofReal (w n ω))).map (Z n))
        ((P.withDensity (fun ω => ENNReal.ofReal (w₀ ω))).map Z₀)

/-- The Möbius gauge may depend on the WHOLE surface. Conditional CLE law is
invariant, so its independence in the surface sense survives that gauge.
from: X-SphereCLE. This is not independence under arbitrary homeomorphisms. -/
def SurfaceDecorationTransfer : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → ST2.Sphere ≃ₜ ST2.Sphere), (∀ x, ST2.IsMobius (g x)) →
    Measurable (fun p : X × ST3.LoopCollection => (p.1,ST3.mapCollection (g p.1) p.2)) →
    (μ.prod (ST3.cle4Law : Measure ST3.LoopCollection)).map
      (fun p => (p.1,ST3.mapCollection (g p.1) p.2)) =
        μ.prod (ST3.cle4Law : Measure ST3.LoopCollection)

end CriticalFK.S16
