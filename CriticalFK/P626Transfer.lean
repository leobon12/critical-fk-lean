import CriticalFK.S41DefsLaws

/-! P626: transfer of arbitrary almost-sure events under the bounded-test
form of total variation. The event need not be Borel: a measurable null
superset is used separately for each approximating measure. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CriticalFK.P626

variable {X : Type*} [MeasurableSpace X]

theorem null_bound_of_tests {μ ν : Measure X} {ε : ℝ}
    (h : ∀ F : X → ℝ≥0∞, Measurable F → (∀ x, F x ≤ 1) →
      (∫⁻ x, F x ∂ν) ≤ (∫⁻ x, F x ∂μ) + ENNReal.ofReal ε)
    {A : Set X} (hA : μ A = 0) : ν A ≤ ENNReal.ofReal ε := by
  obtain ⟨B, hAB, hB, hB0⟩ := exists_measurable_superset_of_null hA
  have hF := h (B.indicator fun _ => 1) (measurable_const.indicator hB)
    (fun x => by by_cases hx : x ∈ B <;> simp [hx])
  have hbound : ν B ≤ ENNReal.ofReal ε := by
    simpa [lintegral_indicator, hB, hB0] using hF
  exact (measure_mono hAB).trans hbound

theorem ae_of_approximate_tests {ν : Measure X} {P : X → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∃ μ : Measure X,
      (∀ᵐ x ∂μ, P x) ∧
      ∀ F : X → ℝ≥0∞, Measurable F → (∀ x, F x ≤ 1) →
        S41.Within (∫⁻ x, F x ∂μ) (∫⁻ x, F x ∂ν) ε) :
    ∀ᵐ x ∂ν, P x := by
  rw [ae_iff]
  by_contra hpos
  obtain ⟨ε, hε, hεA⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hpos)
  obtain ⟨μ, hμ, htest⟩ := h ε (by exact_mod_cast hε)
  have hbound := null_bound_of_tests (fun F hF hb => (htest F hF hb).2)
    (ae_iff.1 hμ)
  rw [ENNReal.ofReal_coe_nnreal] at hbound
  exact (not_lt_of_ge hbound) hεA

#print axioms null_bound_of_tests
#print axioms ae_of_approximate_tests

end CriticalFK.P626
