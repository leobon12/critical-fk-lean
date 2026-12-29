import CriticalFK.S01StatementsLocal
import CriticalFK.P11MeasurableScalar
import CriticalFK.P11TwoChartScalar
import MoT.S15O3F
import MoT.Pf.S17_N17_5g

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P43
open ST2 S01

/-- The canonical lateral law is a genuine Gaussian field. -/
theorem lateral_gaussian : MoT.IsGaussField ⊤ MoT.latC lateralLaw := by
  unfold lateralLaw MoT.gaussField
  rw [dif_pos MoT.S03F3.exists_latC]
  exact MoT.S03F3.exists_latC.choose_spec

/-- Inversion invariance supplies a regular second chart. -/
theorem lateral_round_exists :
    ∀ᵐ h ∂lateralLaw, ∃ H : HMinusOne, scalarPlane H = h := by
  have hm := Lib.N2_3R.measurable_restrictField (show deletedPlane ≤ ⊤ from le_top)
  have hi := MoT.S03F3.symm_plane.2.2
  have hk : ∀ᵐ k ∂lateralLaw.map (restrictField deletedPlane),
      ∃ f : PlaneField, NegSobolev (1 / 8) f ∧ restrictField deletedPlane f = k := by
    apply MoT.S15O3.ae_map_law hm.aemeasurable
    filter_upwards [MoT.S15O3.ae_latC] with f hf
    exact ⟨f, hf, rfl⟩
  change ∀ᵐ k ∂(MoT.gaussField ⊤ MoT.latC).map (restrictField deletedPlane),
      ∃ f : PlaneField, NegSobolev (1 / 8) f ∧ restrictField deletedPlane f = k at hk
  rw [← hi.2] at hk
  have hk' := ae_of_ae_map hi.1 hk
  filter_upwards [MoT.S15O3.ae_latC, hk'] with h hh hk
  obtain ⟨k, hreg, he⟩ := hk
  exact P11.two_chart_scalar hh hreg he.symm

theorem localField_zero (H : HMinusOne) : localField 0 H = scalarPlane H := by
  simp [localField, Lib.N25_2.regular_zero]

theorem lateral_scalar_spec :
    ∀ᵐ h ∂lateralLaw, scalarPlane (scalarize 0 h) = h := by
  filter_upwards [lateral_round_exists] with h hh
  obtain ⟨H, hH⟩ := hh
  have h := ST2.scalarize_spec 0 h ⟨H, (localField_zero H).trans hH⟩
  rwa [localField_zero] at h

theorem lateral_represents :
    ∀ᵐ h ∂lateralLaw, RepresentsScalar (scalarize 0 h) h := by
  filter_upwards [lateral_scalar_spec] with h hh
  simpa only [hh] using ST2.scalarPlane_spec (scalarize 0 h)

theorem lateral_radial_zero (φ : PlaneTest)
    (hφ : ∀ (a z : ℂ), ‖a‖ = 1 → φ (a * z) = φ z) :
    ∀ᵐ h ∂lateralLaw, h φ = 0 := by
  apply MoT.Pf.S17_N17_5g.ae_zero φ
  intro z
  by_cases hz : z = 0
  · simp [hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    have ha : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.2 hz)
    simpa only [div_mul_cancel₀ _ hn] using hφ (z / (‖z‖ : ℂ)) (‖z‖ : ℂ) ha

end CriticalFK.P43
