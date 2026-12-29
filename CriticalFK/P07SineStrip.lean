import CriticalFK.P07SineHalfPlane
import CriticalFK.P07StripBasic
import SupercriticalConformalCovariance.ZBConformal.GFFLaw

noncomputable section
open MeasureTheory ProbabilityTheory IGBlueprint Set Filter
open scoped ENNReal Topology

namespace CriticalFK.P07.Sine
open MoT MoT.S03F1 MoT.S03F3
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

theorem exp_bijection : IsConformalBijection Complex.exp strip hWin := by
  have hc := MoT.S03F3.conf_strip (V := strip) Set.Subset.rfl
  refine ⟨hc.diff, hc.maps, hc.inj, ?_⟩
  intro w hw
  have hwi : 0 < w.im := hw
  have hw0 : w ≠ 0 := by intro h; simp [h] at hwi
  refine ⟨Complex.log w, ?_, Complex.exp_log hw0⟩
  change 0 < (Complex.log w).im ∧ (Complex.log w).im < Real.pi
  simp only [Complex.log_im]
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr (le_of_lt hw)) ?_,
    Complex.arg_lt_pi_iff.mpr (Or.inr (ne_of_gt hw))⟩
  intro h
  exact (ne_of_gt hw) (Complex.arg_eq_zero_iff.mp h.symm).2

/-- Independent stationary modes, with covariance `(2/n) exp(-n|s-t|)`.
There is no zero mode. -/
def modeMeasure : Measure (ℕ → C(ℝ, ℝ)) :=
  Measure.infinitePi fun n : ℕ => modeLaw 2 (n + 1)

instance modeMeasure_probability : IsProbabilityMeasure modeMeasure := by
  unfold modeMeasure
  infer_instance

/-- Measurable distribution-valued sine synthesis on the height-π strip. -/
def stripSynthesis (a : ℕ → C(ℝ, ℝ)) : Fld strip :=
  distPullback exp_bijection (restrictField hWin (synthesis a))

theorem measurable_stripSynthesis : Measurable stripSynthesis :=
  (measurable_distPullback exp_bijection).comp
    ((IGBlueprint.Lib.N25_2.measurable_restrictField le_top).comp measurable_synthesis)

/-- The synthesis has exactly the strip GFF law used by the statement. -/
theorem stripSynthesis_law : modeMeasure.map stripSynthesis = stripLaw := by
  have hm : Measurable (fun a => restrictField hWin (synthesis a)) :=
    (IGBlueprint.Lib.N25_2.measurable_restrictField le_top).comp measurable_synthesis
  change modeMeasure.map (distPullback exp_bijection ∘
    (fun a => restrictField hWin (synthesis a))) = stripLaw
  rw [← Measure.map_map (measurable_distPullback exp_bijection) hm]
  change ((mlaw (fun n : ℕ => (n, false)) 2).map
    (fun a => restrictField hWin (synthesis a))).map (distPullback exp_bijection) = stripLaw
  rw [synthesis_halfPlane_law]
  exact IGBlueprint.Lib.N25_2.map_eq_gffLaw_zero strip_admissible
    (isZeroBoundaryGFF_distPullback exp_bijection
      (IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw_zero
        (LQGMetric.zbAdmissible_of_subset_H Set.Subset.rfl)))

/-- The literal sine expansion, simultaneously for all smooth compact tests. -/
theorem stripSynthesis_series :
    ∀ᵐ a ∂modeMeasure, ∀ φ : Test strip,
      HasSum (fun n : ℕ => ∫ z : ℂ,
        a n z.re * Real.sin (((n : ℝ) + 1) * z.im) * φ z)
        (stripSynthesis a φ) := by
  filter_upwards [synthesis_halfPlane_series] with a ha
  intro φ
  have h := ha (confPushTest exp_bijection φ)
  change HasSum _ (restrictField hWin (synthesis a)
    (confPushTest exp_bijection φ))
  convert h using 1
  funext n
  rw [integral_mul_confPushTest exp_bijection φ]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [norm_exp_log]
  have hs := ang_exp (n, false) z
  simp only [ang, Bool.false_eq_true, ite_false] at hs
  rw [hs]

end CriticalFK.P07.Sine
