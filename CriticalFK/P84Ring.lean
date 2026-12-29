import CriticalFK.P84Sums
import CriticalFK.P84Laws

/-! `U3.ring`: the exact ring identity. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P84
open ST1 S03

theorem model_integral (n : ℕ+) (φ : ST1.F n → ℝ) :
    ∫ M, φ M ∂FiniteModel.finiteModelMeasure n = (FiniteModel.partitionFunction n : ℝ)⁻¹ *
      ∑ M : ST1.F n, (FiniteModel.classWeight M : ℝ) * φ M := by
  unfold FiniteModel.finiteModelMeasure
  have (M : ST1.F n) : IsFiniteMeasure
      ((FiniteModel.classWeight M : ℝ≥0∞) • Measure.dirac M) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.natCast_lt_top _
  rw [integral_smul_measure, integral_finsetSum_measure (fun _ _ => Integrable.of_finite)]
  simp [integral_smul_measure]

theorem filling_integral (hg : U3_gasketWeights) (hr : E3_3) (n k l : ℕ) (test : Filling k l → ℝ) :
    ∫ q, (if q.2 ∈ volumeConstraint n k l then test q else 0) ∂ringFillings k l =
      ∑ q ∈ Good n k l, (ringFillings k l).real {q} * test q := by
  have := (laws_probability hg hr k l).2.2
  have e : (fun q : Filling k l => if q.2 ∈ volumeConstraint n k l then test q else 0) =
      fun q => ∑ r ∈ Good n k l, ({r} : Set (Filling k l)).indicator (fun _ => test r) q := by
    funext q
    by_cases h : q.2 ∈ volumeConstraint n k l
    · rw [ite_eq_left h, Finset.sum_eq_single q]
      · simp
      · intro r _ hr; exact Set.indicator_of_notMem (fun h => hr h.symm) _
      · intro h'; exact (h' ((mem_good q).mpr h)).elim
    · rw [ite_eq_right h, Finset.sum_eq_zero]
      intro r hr
      refine Set.indicator_of_notMem ?_ _
      rintro rfl
      exact h ((mem_good _).mp hr)
  rw [e, integral_finsetSum _ (fun r _ => (integrable_const (test r)).indicator
    (measurableSet_singleton r))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_indicator_const _ (measurableSet_singleton r), smul_eq_mul]

theorem test_identity (ht : U3_tutte) (hg : U3_gasketWeights) (hr : E3_3) (n : ℕ+) {k l : ℕ}
    (hkl : 0 < k + l) (test : Filling k l → ℝ) :
    ∫ M, testedLoop k l test M ∂FiniteModel.finiteModelMeasure n =
      ringPrefactor n k l * ∫ q, (if q.2 ∈ volumeConstraint n k l then test q else 0)
        ∂ringFillings k l := by
  rw [model_integral, weighted_sum ht n hkl, filling_integral hg hr, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hv := (constraint_iff _ _).mp ((mem_good q).mp hq)
  have hF : ∀ p, F p X ≠ 0 := fun p =>
    (ENNReal.toReal_pos (partition_ne_zero hr p) (partition_finite hg p)).ne'
  have hc : ((k+l).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hZ : Z (n : ℕ) = (FiniteModel.partitionFunction n : ℝ) := by
    unfold Z
    rw [dite_eq_left n.pos]; rfl
  have h := prefactor_identity (n := (n:ℕ)) (Z' := (FiniteModel.partitionFunction n : ℝ))
    (a := diskLoops q.2.1) (b := diskLoops q.2.2) (hF k) (hF l) hc hv
  rw [filling_atom hg hr, ringPrefactor, ringKernel, f, f, normalizedZ, hZ, loopWeight]
  refine Eq.trans ?_ (mul_assoc _ _ _)
  rw [h]
  ring

/-- `U3.ring`. -/
theorem U3_ring_of (ht : S03.U3_tutte) (hg : S03.U3_gasketWeights) (hr : S03.E3_3) :
    S03.U3_ring := by
  refine ⟨ring_cut_unique ht, fun n k l hkl => ?_, fun n k l hkl test _ =>
    test_identity ht hg hr n hkl test, laws_probability hg hr⟩
  have h := test_identity ht hg hr n hkl (fun _ => 1)
  simp_rw [testedLoop_one (ring_cut_unique ht) hkl] at h
  rw [h, expectedRingCount]
  congr 1
  have := (laws_probability hg hr k l).1
  have := (laws_probability hg hr k l).2.1
  have hm : MeasurableSet {q : Filling k l | q.2 ∈ volumeConstraint n k l} :=
    (fillings_finite n k l).measurableSet
  have e : (fun q : Filling k l => if q.2 ∈ volumeConstraint n k l then (1:ℝ) else 0) =
      {q : Filling k l | q.2 ∈ volumeConstraint n k l}.indicator (fun _ => (1:ℝ)) := by
    funext q; rfl
  rw [e, integral_indicator_const _ hm, smul_eq_mul, mul_one, Measure.real]
  congr 1
  have e2 : {q : Filling k l | q.2 ∈ volumeConstraint n k l} = univ ×ˢ volumeConstraint n k l := by
    ext q; simp
  rw [e2, ringFillings, Measure.prod_prod, measure_univ, one_mul, constrainedPair,
    Measure.restrict_apply_univ]

#print axioms U3_ring_of
end CriticalFK.P84
