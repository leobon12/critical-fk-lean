import CriticalFK.P01A09Meas
import CriticalFK.P01A09Tail
import CriticalFK.P01A03

import CriticalFK.P01Locality
import CriticalFK.P01Routing

/-! Critical-charge adaptation of SubcriticalLimit.A09Main.
The noise locality and scaling adapters include dimension two. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge
open CriticalFK.P01.Skel
open SubcriticalLimit
open scoped NNReal ENNReal

namespace CriticalFK.P01.A09

variable {cmax : ℝ} {d : ℕ} [NeZero d]

/-- **`StA09`** from `StA03`. The number `p₀` is that of `StA03`. -/
theorem main_of (hd : 2 ≤ d) (hA03 : StA03 d cmax) : StA09 d cmax := by
  intro K
  obtain ⟨p₀, c, C₀, hp₀, hc, hC₀, hJ⟩ := hA03 K
  refine ⟨p₀, hp₀, fun κ K' hκ hK' => ?_⟩
  obtain ⟨C, hC, h⟩ := er_tail K hc hC₀ hκ hK'
  exact ⟨C, hC, fun {Ω _ P} S Λ D hD A hA n z => ⟨h S Λ D A n z (hJ S Λ D hD A hA n z), er_indep hd S hD A n z⟩⟩

/-- **`StA09` with the measurable version**: one version `Y` of `Er n z`, measurable for the noise of the scales `≤ e^{-n}`, with all exponential tails. -/
theorem main_strong (hd : 2 ≤ d) (hA03 : StA03 d cmax) (K : NoiseKernel d) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ κ K' : ℝ, 0 < κ → 0 < K' → ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Λ : Set ℝ) (D : ℝ → Distribution d → LSCMetric (Space d)), IsFam cmax Λ D →
      ∀ A : ℝ, pE S D Λ A ≤ ENNReal.ofReal p₀ → ∀ (n : ℕ) (z : Space d), ∃ Y : Ω → ℝ≥0∞, Measurable[A02.fineSig S (Real.exp (-n))] Y ∧ Er S D Λ A n z =ᵐ[P] Y ∧
        ∀ v : ℝ, 0 ≤ v → P {ω | ENNReal.ofReal (κ * v) < Y ω} ≤ ENNReal.ofReal (C * Real.exp (-(K' * v))) := by
  obtain ⟨p₀, hp₀, H⟩ := main_of hd hA03 K
  refine ⟨p₀, hp₀, fun κ K' hκ hK' => ?_⟩
  obtain ⟨C, hC, h⟩ := H κ K' hκ hK'
  refine ⟨C, hC, fun {Ω _ P} S Λ D hD A hA n z => ?_⟩
  obtain ⟨Y, hY, hYe⟩ := er_measurable hd S hD A n z
  refine ⟨Y, hY, hYe, fun v hv => (measure_mono_ae ?_).trans ((h S Λ D hD A hA n z).1 v hv)⟩
  filter_upwards [hYe] with ω hω h1
  rw [hω]
  exact h1

/-- **`StA09`.** -/
theorem main (hd : 2 ≤ d) : StA09 d cmax := main_of hd (A03.main hd)

end CriticalFK.P01.A09
