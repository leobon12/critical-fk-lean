import CriticalFK.P07SineSystem
import IGBlueprint.Lib.N37_3Green
import InteractingSLE.WangWu.PrefixLocalGFF

noncomputable section
open MeasureTheory ProbabilityTheory IGBlueprint Set Filter
open scoped ENNReal Topology

namespace CriticalFK.P07.Sine
open MoT MoT.S03F1 MoT.S03F3

theorem pair_eq_greenCov (φ : HTest) :
    pair kernel φ φ = QuantumZipper.zeroGFFTestCov (hWin : Set ℂ) φ φ := by
  rw [IGBlueprint.Lib.N37_3.zeroGFFTestCov_hWin]
  unfold pair
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod ae_off] with z hz
  apply integral_congr_ae
  filter_upwards [hz] with w hw
  by_cases hzH : z ∈ points hWin
  · by_cases hwH : w ∈ points hWin
    · rw [kernel_eq_greenH hzH hwH hw.2.2]
      ring
    · rw [test_off φ hwH]
      ring
  · rw [test_off φ hzH]
    ring

theorem halfPlaneLaw_gaussian : IsGauss hWin kernel (gffLaw hWin 0) id := by
  have ha : LQGMetric.ZBAdmissible hWin :=
    LQGMetric.zbAdmissible_of_subset_H Set.Subset.rfl
  have hp : IsProbabilityMeasure (gffLaw hWin 0) :=
    IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw ha locallyIntegrableOn_zero
  have hg := IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw_zero ha
  refine ⟨hp, measurable_id.aemeasurable, fun φ => ?_⟩
  rw [pair_eq_greenCov, charGaussian_zero]
  calc
    (∫ h, cis (id h φ) ∂gffLaw hWin 0) =
        ∫ h, Complex.exp (Complex.I * (id h φ : ℂ)) ∂gffLaw hWin 0 := by
      apply integral_congr_ae
      filter_upwards [] with h
      simp only [cis]
      rw [mul_comm]
    _ = ((Real.exp (-(1 / 2) * QuantumZipper.zeroGFFTestCov (hWin : Set ℂ) φ φ) : ℝ) : ℂ) :=
      InteractingSLE.WangWu.integral_cexp_of_isZeroBoundaryGFF hg φ
    _ = _ := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring

/-- The sine synthesis restricts to the canonical zero-Dirichlet field law. -/
theorem synthesis_halfPlane_law :
    (mlaw (fun n : ℕ => (n, false)) 2).map
      (fun a => restrictField hWin (synthesis a)) = gffLaw hWin 0 := by
  have h1 := (synthesis_gaussian.restrict (V := hWin) le_top).map_eq
  have h2 := halfPlaneLaw_gaussian.map_eq
  rw [Measure.map_id] at h2
  exact h1.trans h2.symm

theorem synthesis_halfPlane_series :
    ∀ᵐ a ∂mlaw (fun n : ℕ => (n, false)) 2,
      ∀ φ : HTest, HasSum (fun n : ℕ =>
        ∫ z, a n (Real.log ‖z‖) * Real.sin (((n : ℝ) + 1) * z.arg) * φ z)
        (restrictField hWin (synthesis a) φ) := by
  filter_upwards [synthesis_spec] with a ha
  intro φ
  have h := ha.2.2 (asTest ⊤ φ)
  rw [restrict_eval le_top]
  simpa only [asTest_apply le_top] using h

end CriticalFK.P07.Sine
