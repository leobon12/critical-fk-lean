import CriticalFK.S13DefsArea
import CriticalFK.F05Defs
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace CriticalFK.S13

/-- L7.21-scales, p.128. At a fixed positive perimeter ratio lambda, the
peeling clock changes by lambda and the triangle unit by lambda squared.
The inverse N is defined by its asymptotic-inverse property, not by rounding
an unspecified real formula. from: E5.1; logarithm algebra; regular variation
of the explicit S03.B sequence and its asymptotic inverse. -/
def L7_21_scales : Prop :=
  ∀ (P P' : ℕ → ℝ) (lam : ℝ), 0 < lam →
    Tendsto P atTop atTop → Tendsto P' atTop atTop →
    Tendsto (fun j => P' j / P j) atTop (𝓝 lam) →
    Tendsto (fun j => F05.peelingTime (P' j) / F05.peelingTime (P j)) atTop (𝓝 lam) ∧
    ∀ N : ℝ → ℕ, Tendsto N atTop atTop →
      Tendsto (fun x => S03.B (N x) / x) atTop (𝓝 1) →
      Tendsto (fun j => (N (P' j) : ℝ) / (N (P j) : ℝ)) atTop (𝓝 (lam ^ 2))

/-- L7.21-kernels, p.128. General known-density/unit-coordinate transfer.
It compares kernels of the same experiment, with explicit conversion of the
payload too, and makes no assertion about a graph-distance scaling exponent.
from: L7.13; standard measurable coordinate transport. -/
def L7_21_kernels : Prop :=
  ∀ (S U S' U' : Type) [MeasurableSpace S] [MeasurableSpace U]
    [MeasurableSpace S'] [MeasurableSpace U']
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (K : Kernel S U) [IsMarkovKernel K]
    (s : S ≃ᵐ S') (u : U ≃ᵐ U') (w : S → ℝ≥0∞), Measurable w →
    (∫⁻ x, w x ∂ρ) ≠ 0 → (∫⁻ x, w x ∂ρ) ≠ ∞ →
    let Q := (F08.tilt (ρ ⊗ₘ K) (fun z => w z.1)).map
      (fun z => (s z.1, u z.2))
    Q = Q.fst ⊗ₘ (K.comap s.symm s.symm.measurable).map u

/-- L7.21-reference, p.128. On each common compact valid range the two actual
reference limits are positive known-parameter changes of density after converting
units. `old` and `new` use ONE common extraction and common/converted cost units.
from: D7.14, U7.4-gaussian, exact identity of words/runs/disks at exact sizes.
No global equivalence outside the common supported range is asserted. -/
def L7_21_reference {S U S' U' : Type} [MeasurableSpace S] [MeasurableSpace U]
    [MeasurableSpace S'] [MeasurableSpace U']
    (old : Measure (S × U)) (new : Measure (S' × U'))
    (s : S ≃ᵐ S') (u : U ≃ᵐ U') : Prop :=
  IsProbabilityMeasure old ∧ IsProbabilityMeasure new ∧
  ∃ w : S → ℝ≥0∞, Measurable w ∧
    (∀ᵐ x ∂old.fst, 0 < w x ∧ w x < ∞) ∧
    (∫⁻ x, w x ∂old.fst) ≠ 0 ∧ (∫⁻ x, w x ∂old.fst) ≠ ∞ ∧
    new = (F08.tilt old (fun z => w z.1)).map (fun z => (s z.1, u z.2))

/-- L7.21, p.128. The scale ratios and known-density conversion preserve
matched reference kernels on common localized supported parameter classes.
from: L7.21-scales, L7.21-reference, L7.21-kernels; E7.2.
The numeric coordinate map is `convertUnits lam costRatio` (inverse ratios). -/
def L7_21 {S U S' U' : Type} [MeasurableSpace S] [MeasurableSpace U]
    [MeasurableSpace S'] [MeasurableSpace U']
    (old : Measure (S × U)) (new : Measure (S' × U'))
    (s : S ≃ᵐ S') (u : U ≃ᵐ U') : Prop :=
  L7_21_scales ∧ L7_21_reference old new s u ∧
  ∀ (K : Kernel S U) [IsMarkovKernel K], old = old.fst ⊗ₘ K →
    new = new.fst ⊗ₘ (K.comap s.symm s.symm.measurable).map u

end CriticalFK.S13
