import CriticalFK.F04StoppedDynkin
import CriticalFK.F04CompactTests
import CriticalFK.F04MartingaleRightCont

/-! # Dynkin's formula at stopping times of the right-continuous filtration. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Markov
open CriticalFK.F04.Semigroup

theorem raw_dynkin_rightCont {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {f : (ℝ × ℝ) → ℝ} (hf : Continuous f) {C K : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hL : ∀ z u, |leftDifference f z u| ≤ K * u ^ 2)
    (hR : ∀ z u, |rightDifference f z u| ≤ K * u ^ 2) (z : ℝ × ℝ) :
    Martingale (dynkin f z) 𝓕.rightCont P := by
  letI := hP.1
  have hM := raw_dynkin_martingale hP h𝓕 hf hC hK hL hR z
  let B : ℝ := 2 * ∫ u, envelope C K u
  have hgb : ∀ q, |pairGenerator f q| ≤ B := fun q =>
    ((abs_add_le _ _).trans (add_le_add (leftGenerator_bound hf.measurable hC hK hL q)
      (rightGenerator_bound hf.measurable hC hK hR q))).trans_eq (by dsimp [B]; ring)
  have hB : 0 ≤ B := (abs_nonneg (pairGenerator f 0)).trans (hgb 0)
  apply martingale_rightCont_locallyBounded
    hM (fun w t => (dynkin_rightContinuous h𝓕 hf hC hK hL hR z w t).mono
      Ioi_subset_Ici_self) (fun T => C + B * (T : ℝ))
  intro T w t ht
  change |f (z + w.val t) - driftIntegral (pairGenerator f) z t w| ≤ C + B * T
  apply (abs_sub _ _).trans
  apply add_le_add (hC _)
  exact (driftIntegral_bound hgb z t w).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hB)

theorem raw_stopped_compact_identity {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {f : (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) (z : ℝ × ℝ)
    {σ τ : CadlagPath → ℝ≥0}
    (hσ : IsStoppingTime 𝓕.rightCont (fun w => (σ w : WithTop ℝ≥0)))
    (hτ : IsStoppingTime 𝓕.rightCont (fun w => (τ w : WithTop ℝ≥0)))
    (hle : ∀ w, σ w ≤ τ w) {T : ℝ≥0} (hT : ∀ w, τ w ≤ T)
    {A : Set CadlagPath} (hA : MeasurableSet[hσ.measurableSpace] A) :
    (∫ w in A, dynkin f z (σ w) w ∂P) = ∫ w in A, dynkin f z (τ w) w ∂P := by
  letI := hP.1
  obtain ⟨C, K, hK, hC, hL, hR⟩ := compact_test_bounds hf hs
  have h := InteractingSLE.setIntegral_stoppedValue_eq_of_rightContinuous
    (raw_dynkin_rightCont hP h𝓕 hf.continuous hC hK hL hR z)
    (dynkin_rightContinuous h𝓕 hf.continuous hC hK hL hR z) hσ hτ
    (fun w => WithTop.coe_le_coe.mpr (hle w)) (fun w => WithTop.coe_le_coe.mpr (hT w)) hA
  simpa only [stoppedValue, WithTop.untopA, WithTop.untopD_coe] using h

theorem raw_stopped_compact_mean {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {f : (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) (z : ℝ × ℝ)
    {τ : CadlagPath → ℝ≥0}
    (hτ : IsStoppingTime 𝓕.rightCont (fun w => (τ w : WithTop ℝ≥0)))
    {T : ℝ≥0} (hT : ∀ w, τ w ≤ T) :
    (∫ w, dynkin f z (τ w) w ∂P) = f z := by
  letI := hP.1
  have hσ : IsStoppingTime 𝓕.rightCont (fun _ : CadlagPath => (0 : WithTop ℝ≥0)) :=
    isStoppingTime_const 𝓕.rightCont 0
  have h := raw_stopped_compact_identity hP h𝓕 hf hs z
    (σ := fun _ => 0) hσ hτ (fun _ => zero_le) hT (A := univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  have h0 : (∫ w, dynkin f z 0 w ∂P) = f z := by
    apply integral_eq_const
    filter_upwards [hP.2.1.zero, hP.2.2.1.zero] with w hL0 hR0
    have hw : w.val 0 = 0 := Prod.ext hL0 hR0
    simp [dynkin, driftIntegral, hw]
  exact h.symm.trans h0

#print axioms raw_dynkin_rightCont
#print axioms raw_stopped_compact_mean

end CriticalFK.F04.Markov
