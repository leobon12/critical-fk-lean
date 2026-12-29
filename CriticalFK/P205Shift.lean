import CriticalFK.S10StatementsReconstruction
import IGBlueprint.Lib.N25_1PlaneMarkov
import IGBlueprint.Lib.N21_2FinModA
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N27_1CapTV
import IGBlueprint.Lib.N28_4Seeds
import IGBlueprint.Lib.N43_3FinMirFld
import LQGMetric.Papers.MQ.ZBCM

/-! U6.1e, part 1: the average of the two Cameron-Martin shifts by `θ` and `-θ` dominates the
law of the zero-boundary field, because `(e^X + e^{-X}) / 2 ≥ 1`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P205
open S10 IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB LQGMetric.MQ QuantumZipper.CameronMartin
  QuantumZipper QuantumZipper.K3 LQGMetric.MarkovHarm InteractingSLE.GFF

variable {U : Window}

/-- All pairings of a distribution. -/
def evAll (g : Fld U) (φ : Test U) : ℝ := g φ

theorem measurable_evAll : Measurable (evAll (U := U)) :=
  measurable_pi_iff.2 fun φ => measurable_distOn_apply φ

/-- Cameron-Martin for one compactly supported shift, on events. -/
theorem shift_apply_event (hU : ZBAdmissible U) (hne : (points U).Nonempty)
    {Q : Measure (Fld U)} (hQ : IsZBGFFProcess U (fun φ (g : Fld U) => g φ) Q) (f : zsSub (U : Set ℂ))
    {A : Set (Fld U)} (hA : MeasurableSet A) :
    Q ((· + regular U f.1) ⁻¹' A) = ∫⁻ g in A, ENNReal.ofReal
      (Real.exp (g (cmTestOn f) - dirichletEnergyOn (points U) f.1 / 2)) ∂Q := by
  obtain ⟨B, hB, rfl⟩ := hA
  have hB' : MeasurableSet B := hB
  have h : ((tiltMeasure (fun φ (g : Fld U) => g φ) Q (cmSigma f)).map evAll) B =
      (Q.map fun (ω : Fld U) (j : Test U) => ω j + ∫ x, f.1 x * j x) B :=
    congrArg (fun μ => μ B) (map_tiltMeasure_cmSigma hU hne hQ f)
  rw [Measure.map_apply measurable_evAll hB', Measure.map_apply _ hB'] at h
  · have hr (φ : Test U) : regular U f.1 φ = ∫ x, f.1 x * φ x :=
      N25_2.regular_apply (f.2.1.continuous.locallyIntegrable.locallyIntegrableOn _) φ
    have e1 : (fun (ω : Fld U) (j : Test U) => ω j + ∫ x, f.1 x * j x) ⁻¹' B =
        (· + regular U f.1) ⁻¹' (evAll ⁻¹' B) := by
      ext ω
      simp only [mem_preimage]
      have : (fun j : Test U => ω j + ∫ x, f.1 x * j x) = evAll (ω + regular U f.1) := by
        funext j
        show _ = ω j + regular U f.1 j
        rw [hr]
      rw [this]
    rw [e1] at h
    refine h.symm.trans ?_
    rw [tiltMeasure, withDensity_apply _ (measurable_evAll hB')]
    refine lintegral_congr fun g => ?_
    have e2 : CameronMartin.comb (fun φ (g : Fld U) => g φ) (cmSigma f) g = g (cmTestOn f) := by
      simp only [CameronMartin.comb, cmSigma, Finsupp.support_single _ one_ne_zero,
        Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
    show ((tiltDensity _ Q (cmSigma f) g).toNNReal : ℝ≥0∞) = _
    rw [tiltDensity, covNorm_cmSigma hU hQ, e2]
    rfl
  · exact measurable_pi_iff.2 fun φ => (measurable_distOn_apply φ).add_const _

/-- The symmetric lower bound. -/
theorem symmetric_shift (hU : ZBAdmissible U) (hne : (points U).Nonempty)
    {Q : Measure (Fld U)} (hQ : IsZBGFFProcess U (fun φ (g : Fld U) => g φ) Q) (f : zsSub (U : Set ℂ))
    {A : Set (Fld U)} (hA : MeasurableSet A) :
    ENNReal.ofReal (2 * Real.exp (-(dirichletEnergyOn (points U) f.1 / 2))) * Q A ≤
      Q ((· + regular U f.1) ⁻¹' A) + Q ((· - regular U f.1) ⁻¹' A) := by
  have hn : (fun g : Fld U => g - regular U f.1) = (· + regular U (-f).1) := by
    funext g
    rw [sub_eq_add_neg]
    congr 1
    refine ContinuousLinearMap.ext fun φ => ?_
    have h1 := N25_2.regular_apply (W := U)
      (f.2.1.continuous.locallyIntegrable.locallyIntegrableOn _) φ
    have h2 := N25_2.regular_apply (W := U)
      ((-f).2.1.continuous.locallyIntegrable.locallyIntegrableOn _) φ
    refine Eq.trans (b := -(regular U f.1 φ)) rfl (Eq.trans ?_ h2.symm)
    rw [h1, ← integral_neg]
    exact integral_congr_ae (.of_forall fun x => by simp)
  have hE : dirichletEnergyOn (points U) (-f).1 = dirichletEnergyOn (points U) f.1 := by
    unfold dirichletEnergyOn
    congr 2
    funext z
    show ‖fderiv ℝ (-f.1) z‖ ^ 2 = _
    rw [fderiv_neg, norm_neg]
  have hc : (cmTestOn (-f) : Test U) = -cmTestOn f := N22_1Kern.lap_neg f
  rw [hn, shift_apply_event hU hne hQ f hA, shift_apply_event hU hne hQ (-f) hA, hE, hc,
    ← lintegral_add_left, ← setLIntegral_const]
  · refine lintegral_mono fun g => ?_
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    show _ ≤ Real.exp (g (cmTestOn f) - _) + Real.exp (g (-cmTestOn f) - _)
    rw [map_neg, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    nlinarith [Real.add_one_le_exp (g (cmTestOn f)), Real.add_one_le_exp (-g (cmTestOn f))]
  · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_distOn_apply _).sub_const _))

/-- A domination of finite measures is a bounded density. -/
theorem density_of_le {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℝ≥0∞} (h : ∀ S, MeasurableSet S → ν S ≤ C * μ S) :
    ∃ q : X → ℝ≥0∞, Measurable q ∧ ν = μ.withDensity q ∧ ∀ᵐ x ∂μ, q x ≤ C := by
  have hac : ν ≪ μ := Measure.AbsolutelyContinuous.mk fun S hS h0 =>
    le_antisymm ((h S hS).trans (by rw [h0, mul_zero])) (zero_le)
  have he := Measure.withDensity_rnDeriv_eq ν μ hac
  refine ⟨ν.rnDeriv μ, Measure.measurable_rnDeriv _ _, he.symm, ?_⟩
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
    fun S hS _ => ?_
  rw [← withDensity_apply _ hS, he, setLIntegral_const]
  exact h S hS

end CriticalFK.P205
