import CriticalFK.P62BoundaryLog
import CriticalFK.P62Radius

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62.Boundary
open S32 MoT MoT.Anc

theorem measurable_derivative (ε : ℝ) {U : Window} (f : C(ℝ, ℝ)) :
    Measurable (fun h : Fld U => S04.boundaryDerivativePair h ε f) := by
  have hc : Measurable (fun p : Fld U × ℝ => quantumCircle p.1 (p.2 : ℂ) ε) :=
    (Lib.N76_1Readings.measurable_quantumCircle U).comp
      (measurable_fst.prodMk ((Complex.measurable_ofReal.comp measurable_snd).prodMk measurable_const))
  exact (((f.continuous.measurable.comp measurable_snd).mul
    (measurable_const.sub hc)).mul_const ε |>.mul hc.exp
    |>.stronglyMeasurable.integral_prod_right').measurable

theorem exponential_radius {ε : ℝ} (hε : 0 < ε) {U : Window} (h : Fld U) (x : ℝ) :
    exponential criticalExponent (Real.log (1 / ε)) h x =
      ε * Real.exp (criticalExponent * circle h x (Real.log (1 / ε))) := by
  unfold exponential Kernel.exponential
  rw [criticalExponent_sq]
  rw [show (2 : ℝ) * Real.log (1 / ε) / 2 = Real.log (1 / ε) by ring,
    sub_eq_add_neg, Real.exp_add, P62.radius_time hε, mul_comm]

theorem derivative_integrand {ε : ℝ} (hε : 0 < ε) {z r : ℝ}
    (Z : Fld (ballW z r)) (f : C(ℝ, ℝ)) (x : ℝ)
    (hx : f x = 0 ∨ S31.circle (S03F1.evenFld (ballW z r) Z) (x : ℂ)
      (Real.log (1 / ε)) = criticalExponent * circle Z x (Real.log (1 / ε))) :
    criticalExponent * (f x * ((criticalExponent * Real.log (1 / ε) -
      circle Z x (Real.log (1 / ε))) * exponential criticalExponent (Real.log (1 / ε)) Z x)) =
    f x * (2 * Real.log (1 / ε) - quantumCircle (S03F1.evenFld (ballW z r) Z) (x : ℂ) ε) *
      ε * Real.exp (quantumCircle (S03F1.evenFld (ballW z r) Z) (x : ℂ) ε) := by
  rcases hx with hx | hx
  · simp [hx]
  · simp only [S31.circle, P62.radius_time hε] at hx
    rw [hx, exponential_radius hε, boundary_derivative_coefficient]
    ring

theorem derivative_radius_eventually (hA : C0_Masses) (hR : R_Preparation)
    {z r : ℝ} (hr : 0 < r) {f : C(ℝ, ℝ)} (hf : TestIn (edgeInterval z r) f) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ Z ∂S01.diskLaw z r,
      Integrable (fun x => f x * (2 * Real.log (1 / ε) -
        quantumCircle (S03F1.evenFld (ballW z r) Z) (x : ℂ) ε) * ε *
        Real.exp (quantumCircle (S03F1.evenFld (ballW z r) Z) (x : ℂ) ε)) volume ∧
      criticalExponent * derivMass (Real.log (1 / ε)) f Z =
        S04.boundaryDerivativePair (S03F1.evenFld (ballW z r) Z) ε f := by
  obtain ⟨t₀, -, hcircle⟩ := (hR z r hr).2.2.2 (tsupport f) hf.1 hf.2
  filter_upwards [self_mem_nhdsWithin,
    P62.log_inverse_tendsto.eventually (eventually_ge_atTop t₀),
    P62.log_inverse_tendsto.eventually (mass_signed_eventually hA hR hr hf)] with ε hε hT hM
  filter_upwards [hcircle, hM] with Z hZ hM
  have he x := derivative_integrand hε Z f x (by
    by_cases hx : x ∈ tsupport f
    · exact Or.inr (hZ x hx _ hT)
    · exact Or.inl (image_eq_zero_of_notMem_tsupport hx))
  refine ⟨?_, ?_⟩
  · exact (hM.1.const_mul criticalExponent).congr (ae_of_all _ he)
  · change criticalExponent * (∫ x, f x * ((criticalExponent * Real.log (1 / ε) -
      circle Z x (Real.log (1 / ε))) * exponential criticalExponent (Real.log (1 / ε)) Z x)) = _
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ he)

end CriticalFK.P62.Boundary

namespace CriticalFK.P62
open S32 MoT MoT.Anc

theorem S32_R1_SignedRadius_of (hA : CriticalFK.S32.C0_Masses)
    (hE : CriticalFK.S32.E1_Existence) (hSH : CriticalFK.S32.E3_SH)
    (hR : CriticalFK.S32.R_Preparation) : CriticalFK.S32.R1_SignedRadius := by
  intro z r hr
  refine ⟨Boundary.signed_near_boundary hE hr, fun f hf hc hs => ?_⟩
  let φ : C(ℝ, ℝ) := ⟨f, hf⟩
  have hφ : Boundary.TestIn (edgeInterval z r) φ := ⟨hc, hs⟩
  obtain ⟨hd, hsh, hz⟩ := Boundary.signed_log_limits hA hE hSH hR hr hφ
  have hzero (T : ℝ) (Z : Fld (ballW z r)) : addMass 0 T φ Z =
      S32.mass f (exponential criticalExponent T) Z := by
    simp only [addMass, Kernel.addMass, sub_zero]
    rfl
  have hdR := Boundary.derivative_radius_eventually hA hR hr hφ
  refine ⟨fun ε _ => ((Boundary.measurable_derivative ε φ).comp (hR z r hr).1).aemeasurable,
    hdR.mono fun ε hε => hε.mono fun Z hZ => hZ.1, ?_, ?_, ?_⟩
  · apply Boundary.inProb_iff.mpr
    apply (P59.inMeasure_const_mul (hd.comp log_inverse_tendsto) criticalExponent).congr'
      (hdR.mono fun ε hε => hε.mono fun Z hZ => hZ.2)
      (ae_of_all _ fun Z => (Boundary.boundary_integral z r Z f).symm)
  · exact Boundary.inProb_iff.mpr (by
      simpa [S32.addMass, Kernel.addMass, S32.mass, S32.exponential, φ, Function.comp_def] using
        hsh.comp log_inverse_tendsto)
  · exact Boundary.inProb_iff.mpr (by
      simpa [S32.addMass, Kernel.addMass, S32.mass, S32.exponential, φ, Function.comp_def] using
        (show TendstoInMeasure _ (fun T Z => addMass 0 T φ Z) atTop (fun _ => 0) from hz).comp log_inverse_tendsto)

end CriticalFK.P62
