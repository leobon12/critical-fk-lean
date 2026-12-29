import CriticalFK.P162QuantizedCoupling
import CriticalFK.P162MomentBounds

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162

lemma stepApproximation_of_bins (μ ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a h K e : ℝ} (ha : 0 < a) (hh : 0 < h) (hK : 0 < K) (he : 0 < e) (N : ℕ)
    (hsmall : K * a ≤ e) (hlarge : 2 * K / (a * (N + 1)) ≤ e)
    (hlabel : labelError (μ.map (pairLabel a N)) (ν.map (pairLabel a N)) / h ≤ e / (a * (N + 1) + 1))
    (hcμ : ∀ s, (∫ x, cappedSquare a (coord s x) ∂μ) / h ≤ K / a)
    (hcν : ∀ s, (∫ x, cappedSquare a (coord s x) ∂ν) / h ≤ K / a)
    (htμ : ∀ s, (∫ x, cappedSquare (a * (N + 1)) (coord s x) ∂μ) / h ≤ K / (a * (N + 1)))
    (htν : ∀ s, (∫ x, cappedSquare (a * (N + 1)) (coord s x) ∂ν) / h ≤ K / (a * (N + 1)))
    (hm : ∀ s, |(∫ x, coord s (pairTrunc (a * (N + 1)) x) ∂μ) -
      ∫ x, coord s (pairTrunc (a * (N + 1)) x) ∂ν| / h ≤ e) :
    StepApproximation μ ν (4 * (h * e)) := by
  let R := a * (N + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hv (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ]
      (hc : ∀ s, (∫ x, cappedSquare a (coord s x) ∂ρ) / h ≤ K / a) (s : Bool) :
      (∫ x, (coord s (pairTrunc R x) - coord s (pairValue a (pairLabel a N x))) ^ 2 ∂ρ) ≤ h * e := by
    calc
      _ ≤ a ^ 2 * ∫ x, cappedSquare a (coord s x) ∂ρ := quantized_variance_bound ρ ha N s
      _ ≤ a ^ 2 * ((K / a) * h) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hh).mp (hc s)) (sq_nonneg a)
      _ = h * (K * a) := by field_simp
      _ ≤ h * e := mul_le_mul_of_nonneg_left hsmall hh.le
  have ht (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ]
      (hc : ∀ s, (∫ x, cappedSquare R (coord s x) ∂ρ) / h ≤ K / R) :
      ρ.real {x | pairTrunc R x ≠ x} ≤ h * e := by
    have H1 := (div_le_iff₀ hh).mp (hc true)
    have H2 := (div_le_iff₀ hh).mp (hc false)
    have H3 := mul_le_mul_of_nonneg_left hlarge hh.le
    have H := truncation_tail_bound ρ hR
    change (∫ x, cappedSquare R x.1 ∂ρ) ≤ K / R * h at H1
    change (∫ x, cappedSquare R x.2 ∂ρ) ≤ K / R * h at H2
    calc
      _ ≤ _ := H
      _ ≤ 2 * (K / R * h) := by linarith
      _ = h * (2 * K / R) := by ring
      _ ≤ h * e := H3
  apply quantized_stepApproximation μ ν (pairLabel a N) (measurable_pairLabel ha N)
    (pairTrunc R) (measurable_pairTrunc R) (pairValue a) hR.le (mul_nonneg hh.le he.le)
    (fun x => ⟨truncatedReal_abs hR.le _, truncatedReal_abs hR.le _⟩)
    (fun c => ⟨binValue_abs ha _, binValue_abs ha _⟩)
  · have H := (div_le_iff₀ hh).mp hlabel
    exact H.trans_eq (by dsimp only [R]; ring)
  · exact ht μ htμ
  · exact ht ν htν
  · exact (div_le_iff₀ hh).mp (hm true) |>.trans_eq (mul_comm _ _)
  · exact (div_le_iff₀ hh).mp (hm false) |>.trans_eq (mul_comm _ _)
  · exact hv μ hcμ true
  · exact hv μ hcμ false
  · exact hv ν hcν true
  · exact hv ν hcν false

end CriticalFK.P162
