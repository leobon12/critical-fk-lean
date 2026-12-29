import CriticalFK.P62LogTime

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62
open S01 S31

theorem radius_time {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-Real.log (1 / ε)) = ε := by
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]

theorem exponential_radius {ε : ℝ} (hε : 0 < ε) {U : Window} (h : Fld U) (x : ℂ) :
    exponential 2 (Real.log (1 / ε)) h x =
      ε ^ 2 * Real.exp (2 * quantumCircle h x ε) := by
  unfold exponential S31.circle
  rw [radius_time hε]
  have he : Real.exp (-(2 * Real.log (1 / ε))) = ε ^ 2 := by
    calc
      _ = Real.exp (-Real.log (1 / ε)) ^ 2 := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      _ = _ := by rw [radius_time hε]
  rw [show (2 : ℝ) ^ 2 * Real.log (1 / ε) / 2 = 2 * Real.log (1 / ε) by ring,
    sub_eq_add_neg, Real.exp_add, he, mul_comm]

theorem derivative_integrand_radius {ε : ℝ} (hε : 0 < ε) {U : Window}
    (h : Fld U) (f : C(ℂ, ℝ)) (x : ℂ) :
    f x * ((2 * Real.log (1 / ε) - circle h x (Real.log (1 / ε))) *
      exponential 2 (Real.log (1 / ε)) h x) =
    f x * (2 * Real.log (1 / ε) - quantumCircle h x ε) * ε ^ 2 *
      Real.exp (2 * quantumCircle h x ε) := by
  rw [exponential_radius hε]
  simp only [S31.circle, radius_time hε]
  ring

theorem derivMass_radius {ε : ℝ} (hε : 0 < ε) {U : Window}
    (h : Fld U) (f : C(ℂ, ℝ)) :
    derivMass (Real.log (1 / ε)) f h = derivativePair h ε f := by
  unfold derivMass S31.mass derivativePair
  exact integral_congr_ae (ae_of_all _ fun x => derivative_integrand_radius hε h f x)

theorem addMass_radius {ε : ℝ} (hε : 0 < ε) {U : Window}
    (h : Fld U) (f : C(ℂ, ℝ)) :
    addMass 0 (Real.log (1 / ε)) f h = additivePair h ε f := by
  unfold addMass S31.mass additivePair
  simp only [sub_zero, exponential_radius hε, mul_assoc]

theorem log_inverse_tendsto :
    Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop := by
  simpa only [one_div, Function.comp_def] using
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

/-- Signed tests, all-parameter measurability, and the full radius filter. -/
theorem R1_SignedRadius_of (hA : CriticalFK.S31.A3_Masses)
    (hE : CriticalFK.S31.E1_Existence) (hSH : CriticalFK.S31.E3_SH) :
    CriticalFK.S31.R1_SignedRadius := by
  intro z r hr
  refine ⟨signed_near hE hr, fun f hf => ?_⟩
  obtain ⟨hd, hs, hz⟩ := signed_log_limits hA hE hSH hr hf
  refine ⟨fun ε _ => (measurable_derivative ε f).aemeasurable, ?_, ?_, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin,
      log_inverse_tendsto.eventually (mass_signed_eventually hA hr hf)] with ε hε hI
    filter_upwards [hI] with h hh
    simpa only [derivative_integrand_radius hε] using hh.1
  · apply (hd.comp log_inverse_tendsto).congr' _ (ae_of_all _ fun _ => rfl)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ae_of_all _ fun h => derivMass_radius hε h f
  · apply (hs.comp log_inverse_tendsto).congr' _ (ae_of_all _ fun _ => rfl)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ae_of_all _ fun h => congrArg (fun a => Real.sqrt (Real.log (1 / ε)) * a)
      (addMass_radius hε h f)
  · apply (hz.comp log_inverse_tendsto).congr' _ (ae_of_all _ fun _ => rfl)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ae_of_all _ fun h => addMass_radius hε h f

end CriticalFK.P62
