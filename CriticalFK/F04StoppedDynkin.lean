import CriticalFK.F04DynkinMartingale

/-! # Optional sampling for the actual Cauchy-pair Dynkin martingale. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Markov
open CriticalFK.F04.Semigroup

theorem raw_stopped_dynkin_identity {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {f : (ℝ × ℝ) → ℝ} (hf : Continuous f) {C K : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hL : ∀ z u, |leftDifference f z u| ≤ K * u ^ 2)
    (hR : ∀ z u, |rightDifference f z u| ≤ K * u ^ 2) (z : ℝ × ℝ)
    {σ τ : CadlagPath → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 (fun w => (σ w : WithTop ℝ≥0)))
    (hτ : IsStoppingTime 𝓕 (fun w => (τ w : WithTop ℝ≥0)))
    (hle : ∀ w, σ w ≤ τ w) {T : ℝ≥0} (hT : ∀ w, τ w ≤ T)
    {A : Set CadlagPath} (hA : MeasurableSet[hσ.measurableSpace] A) :
    (∫ w in A, dynkin f z (σ w) w ∂P) = ∫ w in A, dynkin f z (τ w) w ∂P := by
  letI := hP.1
  have h := InteractingSLE.setIntegral_stoppedValue_eq_of_rightContinuous
    (raw_dynkin_martingale hP h𝓕 hf hC hK hL hR z)
    (dynkin_rightContinuous h𝓕 hf hC hK hL hR z) hσ hτ
    (fun w => WithTop.coe_le_coe.mpr (hle w)) (fun w => WithTop.coe_le_coe.mpr (hT w)) hA
  simpa only [stoppedValue, WithTop.untopA, WithTop.untopD_coe] using h

theorem raw_stopped_dynkin_mean {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {f : (ℝ × ℝ) → ℝ} (hf : Continuous f) {C K : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hL : ∀ z u, |leftDifference f z u| ≤ K * u ^ 2)
    (hR : ∀ z u, |rightDifference f z u| ≤ K * u ^ 2) (z : ℝ × ℝ)
    {τ : CadlagPath → ℝ≥0} (hτ : IsStoppingTime 𝓕 (fun w => (τ w : WithTop ℝ≥0)))
    {T : ℝ≥0} (hT : ∀ w, τ w ≤ T) :
    (∫ w, f (z + w.val (τ w)) -
      (∫ r in (0 : ℝ)..(τ w : ℝ), pairGenerator f (z + w.val r.toNNReal)) ∂P) = f z := by
  letI := hP.1
  have hσ : IsStoppingTime 𝓕 (fun _ : CadlagPath => (0 : WithTop ℝ≥0)) :=
    isStoppingTime_const 𝓕 0
  have h := raw_stopped_dynkin_identity hP h𝓕 hf hC hK hL hR z
    (σ := fun _ => 0) hσ hτ (fun _ => zero_le) hT (A := univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  have h0 : (∫ w, dynkin f z 0 w ∂P) = f z := by
    apply integral_eq_const
    filter_upwards [hP.2.1.zero, hP.2.2.1.zero] with w hL0 hR0
    have hw : w.val 0 = 0 := Prod.ext hL0 hR0
    simp [dynkin, driftIntegral, hw]
  exact h.symm.trans h0

#print axioms raw_stopped_dynkin_identity
#print axioms raw_stopped_dynkin_mean

end CriticalFK.F04.Markov
