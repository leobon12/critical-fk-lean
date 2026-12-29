import CriticalFK.P206PlaneNoiseLaw
import CriticalFK.P205Integer
import CriticalFK.P1180Tests

/-! P1180: Dirichlet tests read the noise of a window from the field itself. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open IGBlueprint.Lib.N25_1Fin
open LQGMetric LQGMetric.Blueprint LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
open scoped ENNReal

namespace CriticalFK.P1180
open S10 P206

/-- The noise on tests whose variance tends to zero vanishes along a subsequence. -/
theorem noise_tends {V : Window} {X : AuxiliaryField → PlaneField}
    (hX : IsZBGFFExtOn V ⊤ X auxiliaryLaw) (hm : Measurable X) (ψ : ℕ → PlaneTest)
    (hψ : Tendsto (fun n => greenCov (points V) (ψ n) (ψ n)) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ J ∂auxiliaryLaw, Tendsto (fun n => X J (ψ (s n))) atTop (𝓝 0) := by
  have hme : ∀ n, Measurable fun J => X J (ψ n) := fun n => (measurable_distOn_apply (ψ n)).comp hm
  have h2 : ∀ n, eLpNorm (fun J => X J (ψ n) - 0) 2 auxiliaryLaw =
      ENNReal.ofReal (Real.sqrt (greenCov (points V) (ψ n) (ψ n))) := by
    intro n
    have hL : MemLp (fun J => X J (ψ n)) 2 auxiliaryLaw :=
      (hX.gaussian.hasGaussianLaw_eval (ψ n)).memLp_two
    have hv : ∫ J, (X J (ψ n)) ^ 2 ∂auxiliaryLaw = greenCov (points V) (ψ n) (ψ n) := by
      have h := hX.covariance_eq' (ψ n) (ψ n)
      rw [covariance_self (hme n).aemeasurable, variance_of_integral_eq_zero (hme n).aemeasurable (hX.centered _)] at h
      exact h
    simp only [sub_zero]
    rw [hL.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ← hv, Real.sqrt_eq_rpow]
    simp
  have h3 : TendstoInMeasure auxiliaryLaw (fun n J => X J (ψ n)) atTop fun _ => (0 : ℝ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun n => (hme n).aestronglyMeasurable) aestronglyMeasurable_const ?_
    have h4 : Tendsto (fun n => ENNReal.ofReal (Real.sqrt (greenCov (points V) (ψ n) (ψ n)))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto _).comp hψ)
      simpa using this
    exact h4.congr fun n => (h2 n).symm
  exact h3.exists_seq_tendsto_ae

/-- Real lifts and their noise. -/
theorem lift_sub {V : Window} (P : AuxiliaryProjection V) {J : AuxiliaryField} {T : PlaneField}
    (h : IsRealLift J T) : ∃ k : ℤ, T = shift J.rep (k * commonPeriod) ∧ P.map T = P.map J.rep := by
  obtain ⟨k, hk⟩ := P205.lift_eq h
  exact ⟨k, hk, by rw [hk, P.shift]⟩

/-- A field which is harmonic in the window does not see Dirichlet tests. -/
theorem harmonic_lap {V : Window} {T : PlaneField} (h : HarmonicDist T (points V)) (f : zsSub (points V)) :
    T (lap f) = 0 := by
  obtain ⟨g, hg, hr⟩ := h
  rw [hr (lap f) ((tsupport_lap f).trans f.2.2.2)]
  exact LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic V.isOpen hg (zsTest f.2) f.2.2.2

/-- **The noise tested by `χ` is read from the field by Dirichlet tests.** -/
theorem exists_tests {V : Window} (hV : ZBAdmissible V) (P : AuxiliaryProjection V) (χ : PlaneTest) :
    ∃ f : ℕ → zsSub (points V),
      Tendsto (fun n => ∫ w, χ w * (f n).1 w) atTop (𝓝 (greenCov (points V) χ χ)) ∧
      Tendsto (fun n => ‖gd (up (f n))‖ ^ 2) atTop (𝓝 (greenCov (points V) χ χ)) ∧
      ∀ᵐ J ∂auxiliaryLaw, ∀ T, IsRealLift J T →
        Tendsto (fun n => T (lap (f n))) atTop (𝓝 (P.map T χ)) := by
  obtain ⟨f, h1, h2⟩ := exists_exhaust hV χ
  have h3 : Tendsto (fun n => greenCov (points V) (χ - lap (f n) : PlaneTest) (χ - lap (f n) : PlaneTest))
      atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := greenCov (points V) χ χ)).sub (h1.const_mul 2)).add h2
    rw [show greenCov (points V) χ χ - 2 * greenCov (points V) χ χ + greenCov (points V) χ χ = 0 by ring] at h
    exact h.congr fun n => (green_sub_lap hV χ (f n)).symm
  obtain ⟨s, hs, h4⟩ := noise_tends P.noise
    (P.measurable.comp (Lib.N21_2Fin.measurable_rep commonPeriod_pos)) _ h3
  refine ⟨fun n => f (s n), h1.comp hs.tendsto_atTop, h2.comp hs.tendsto_atTop, ?_⟩
  filter_upwards [h4, P.harmonic] with J h5 h6 T hT
  obtain ⟨k, hk, hG⟩ := lift_sub P hT
  have h7 : ∀ n, T (lap (f (s n))) = P.map J.rep (lap (f (s n))) := fun n => by
    have a := harmonic_lap h6 (f (s n))
    have b : J.rep (lap (f (s n))) - P.map J.rep (lap (f (s n))) = 0 := a
    have c : mass (lap (f (s n))) = 0 := mass_lap _
    rw [hk, Lib.N25_2Pin.shift_apply, c, mul_zero, add_zero]
    linarith
  rw [hG]
  have h8 : Tendsto (fun n => P.map J.rep χ - P.map J.rep (χ - lap (f (s n)))) atTop (𝓝 (P.map J.rep χ - 0)) :=
    tendsto_const_nhds.sub h5
  rw [sub_zero] at h8
  refine h8.congr fun n => ?_
  rw [h7, map_sub]; ring

end CriticalFK.P1180
