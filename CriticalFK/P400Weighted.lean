import CriticalFK.P400Fiber

noncomputable section
open scoped ENNReal BigOperators
open MeasureTheory
namespace CriticalFK.P400

/-- Pointwise domination integrates against arbitrary nonnegative weights.
No measurability assumption on the weight is needed. -/
lemma weighted_le {H : Type*} [MeasurableSpace H] (μ : Measure H)
    (W f : H → ℝ≥0∞) (B : ℝ≥0∞) (hB : B ≠ ⊤) (h : ∀ x, f x ≤ B) :
    (∫⁻ x, W x * f x ∂μ) ≤ B * ∫⁻ x, W x ∂μ := by
  calc
    _ ≤ ∫⁻ x, B * W x ∂μ := lintegral_mono fun x => by
      simpa only [mul_comm B] using mul_le_mul_of_nonneg_left (h x) zero_le
    _ = _ := lintegral_const_mul' _ _ hB

lemma auxiliaryWeighted_of_fiber (h : CriticalFK.S21.AuxiliaryFiberBound) :
    CriticalFK.S21.AuxiliaryWeightedBound := by
  intro lambda theta C c Mlog hl hl' ht ht' hC hc hM
  obtain ⟨Cshell, hs, R₀, hR₀, h⟩ := h lambda theta C c Mlog hl hl' ht ht' hC hc hM
  refine ⟨Cshell, hs, R₀, hR₀, ?_⟩
  intro d R hd hR
  obtain ⟨Cpath, t₀, M, A, p₀, h1, h2, h3, h4, h5, h⟩ := h d R hd hR
  refine ⟨Cpath, t₀, M, A, p₀, h1, h2, h3, h4, h5, ?_⟩
  intro H _ _ _ n steps n₀ e s Ko Ki L hmark hsR htime hlog hn hL hsteps μ W
  exact weighted_le μ W _ _ ENNReal.ofReal_ne_top
    (h H n steps n₀ e s Ko Ki L hmark hsR htime hlog hn hL hsteps)

theorem AuxiliaryWeightedBound_of : CriticalFK.S21.AuxiliaryWeightedBound :=
  auxiliaryWeighted_of_fiber AuxiliaryFiberBound_of

#print axioms AuxiliaryWeightedBound_of
end CriticalFK.P400
