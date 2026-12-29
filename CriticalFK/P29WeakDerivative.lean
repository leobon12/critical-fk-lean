import CriticalFK.P29LocalWeakDerivative
import MoT.S03A10BC

noncomputable section
open Set MeasureTheory Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P29

/-- Finite localization removes the disk buffer from the weak derivative identity. -/
theorem weak_derivative_of_quarter_bound (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ z ∈ f.source, S16.quarterEccentricity f z ≤ (K : ℝ≥0∞))
    {U : Window} (hU : points U ⊆ f.source) (φ : Test U) (i : Fin 2) :
    (∫ z, fderiv ℝ (fun w => φ w) z (coordinateVector i) • f z) =
      -(∫ z, φ z • fderiv ℝ f z (coordinateVector i)) := by
  let φ₀ : PlaneTest := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
  obtain ⟨δ, hδ, hδU⟩ := φ.hasCompactSupport.exists_thickening_subset_open
    f.open_source (φ.tsupport_subset.trans hU)
  let r := δ / 7
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨I, τ, hI, hsum⟩ := MoT.S03A10B.split_test φ₀ hr
  have hb : ∀ p ∈ I, closedBall p (6 * r) ⊆ f.source := by
    intro p hp z hz
    apply hδU
    apply mem_thickening_iff.mpr
    refine ⟨p, hI p hp, ?_⟩
    have hh := mem_closedBall.mp hz
    dsimp [r] at hh
    linarith
  have hτsource : ∀ p ∈ I, tsupport (τ p) ⊆ f.source := by
    intro p hp
    exact (τ p).tsupport_subset.trans
      (ball_subset_closedBall.trans
        ((closedBall_subset_closedBall (by linarith : r ≤ 6 * r)).trans (hb p hp)))
  have hcd : ∀ p, ContDiff ℝ (1 : ℕ∞) (fun z => τ p z) :=
    fun p => (τ p).contDiff.of_le (by simp)
  have hleft : ∀ p ∈ I, Integrable (fun z =>
      fderiv ℝ (fun w => τ p w) z (coordinateVector i) • f z) :=
    fun p hp => integrable_partial_test_smul f (hcd p) (τ p).hasCompactSupport
      (hτsource p hp) (coordinateVector i)
  have hrightτ : ∀ p ∈ I, Integrable (fun z => τ p z • fderiv ℝ f z (coordinateVector i)) :=
    fun p hp => integrable_test_smul_derivative f K h (τ p).continuous (τ p).hasCompactSupport
      (hτsource p hp) (coordinateVector i)
  have heq : (fun z => φ z) = fun z => ∑ p ∈ I, τ p z := funext hsum
  have hd : ∀ z, fderiv ℝ (fun w => φ w) z (coordinateVector i) =
      ∑ p ∈ I, fderiv ℝ (fun w => τ p w) z (coordinateVector i) := by
    intro z
    rw [heq, fderiv_fun_sum (fun p _ => (hcd p).differentiable (by simp) z)]
    simp
  calc
    _ = ∑ p ∈ I, ∫ z, fderiv ℝ (fun w => τ p w) z (coordinateVector i) • f z := by
      simp_rw [hd, Finset.sum_smul]
      exact integral_finsetSum I hleft
    _ = ∑ p ∈ I, -(∫ z, τ p z • fderiv ℝ f z (coordinateVector i)) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact weak_derivative_on_disk f K h hr (hb p hp) (hcd p) (τ p).hasCompactSupport
        (τ p).tsupport_subset i
    _ = -(∫ z, φ z • fderiv ℝ f z (coordinateVector i)) := by
      rw [Finset.sum_neg_distrib, ← integral_finsetSum I hrightτ]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change (∑ p ∈ I, τ p z • fderiv ℝ f z (coordinateVector i)) = _
        rw [← Finset.sum_smul, ← hsum z]
        rfl

/-- Sobolev regularity with the measurable classical partial derivatives as witnesses. -/
theorem w12_of_quarter_bound (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ z ∈ f.source, S16.quarterEccentricity f z ≤ (K : ℝ≥0∞))
    (U : Window) (hU : points U ⊆ f.source) : S16.W12On U f := by
  refine ⟨fun i z => fderiv ℝ f z (coordinateVector i),
    fun i => measurable_fderiv_apply_const ℝ f (coordinateVector i), ?_, ?_⟩
  · intro Q hQ hQU
    refine ⟨?_, fun i => integrableOn_sq_norm_fderiv_apply f K h hQ
      (hQU.trans hU) (coordinateVector i)⟩
    exact (((f.continuousOn.mono (hQU.trans hU)).norm).pow 2).integrableOn_compact hQ
  · intro φ i
    simpa only [coordinateVector, Complex.real_smul] using
      weak_derivative_of_quarter_bound f K h hU φ i

end CriticalFK.P29
