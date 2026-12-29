import CriticalFK.P191AreaMarks
import CriticalFK.P191FiniteNonempty
import CriticalFK.P191MarkedBundle
import CriticalFK.P189Length

/-! Probability normalization for every edge count, and finite counting
intensities. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P191
open ST1 FiniteModel

instance sampleMeasure_probability (n : ℕ+) : IsProbabilityMeasure (sampleMeasure n) := by
  constructor
  unfold sampleMeasure
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_sigma_in _) MeasurableSet.univ,
    preimage_univ, measure_univ, mul_one]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast (partitionFunction_pos n).ne') (by finiteness)

instance finiteSphereLaw_probability (n : ℕ) : IsProbabilityMeasure (S09.finiteSphereLaw n) := by
  have := sampleMeasure_probability ⟨n + 1, Nat.succ_pos n⟩
  exact (Measure.isProbabilityMeasure_map_iff (measurable_sigma_in _).aemeasurable).2 this

/-- This proof is uniform in the laws of the sphere and its loop collection. -/
theorem sampling_probability (P : Measure ST2.State) (ν : Measure ST3.LoopCollection)
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (P189.samplingOf P ν) := by
  constructor
  rw [P189.samplingOf, Measure.bind_apply MeasurableSet.univ P189.sampling_measurable.aemeasurable]
  have h (x : ST2.State × ST3.LoopCollection) :
      ((ST2.threeAreaMarks (x.1.2 : Measure ST3.Sphere)).map (fun p => (x,p))) univ = 1 := by
    have := P49.threeAreaMarks_probability (x.1.2 : Measure ST3.Sphere)
    rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, preimage_univ, measure_univ]
  simp only [h, lintegral_one, measure_univ]

/-- The kernel in the definition of `finiteMarkedLaw`. -/
def countingKernel (x : S09.FiniteSample) : Measure S09.FiniteMarked :=
  ((∑ i : S09.SourceLoop x, Measure.dirac i).prod S08.fairSide).map (Sigma.mk x)

theorem countingKernel_mass (x : S09.FiniteSample) :
    countingKernel x univ = Fintype.card (S09.SourceLoop x) := by
  have hm : Measurable (fun p : S09.SourceLoop x × Bool => (⟨x, p⟩ : S09.FiniteMarked)) :=
    symm_measurable.comp (insertLoop_measurable x)
  change Measure.map (fun p : S09.SourceLoop x × Bool => (⟨x, p⟩ : S09.FiniteMarked)) _ univ = _
  have h1 : S08.fairSide univ = 1 := measure_univ
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
    Measure.prod_prod, h1, mul_one]
  simp

theorem countingKernel_mass_le (x : S09.FiniteSample) :
    countingKernel x univ ≤ 4 * (x.1 : ℕ) := by
  rw [countingKernel_mass]
  have h : Fintype.card (S09.SourceLoop x) ≤ Fintype.card (Flag x.1) :=
    Fintype.card_le_of_injective (fun i : S09.SourceLoop x => i.out)
      (fun i j h => by
        dsimp only at h
        exact i.out_eq.symm.trans ((congrArg _ h).trans j.out_eq))
  exact_mod_cast h.trans_eq (P84.flag_card x.1)

theorem size_measurable : Measurable (fun x : S09.FiniteSample => (x.1 : ℕ)) := by
  apply measurable_sigma_out
  intro n
  exact (measurable_const : Measurable fun _ : ST1.Sample n => (n : ℕ))

theorem finiteSphere_size (n : ℕ) :
    ∀ᵐ x ∂S09.finiteSphereLaw n, (x.1 : ℕ) = n + 1 := by
  apply (ae_map_iff (measurable_sigma_in _).aemeasurable
    (size_measurable (measurableSet_singleton (n + 1)))).2
  exact ae_of_all _ fun _ => rfl

instance finiteMarkedLaw_finite (n : ℕ) : IsFiniteMeasure (S09.finiteMarkedLaw n) := by
  constructor
  rw [S09.finiteMarkedLaw, Measure.bind_apply MeasurableSet.univ countingKernel_measurable.aemeasurable]
  calc
    _ ≤ ∫⁻ _x, (4 * (n + 1) : ℝ≥0∞) ∂S09.finiteSphereLaw n := lintegral_mono_ae ?_
    _ = 4 * (n + 1) := by simp
    _ < ⊤ := by finiteness
  filter_upwards [finiteSphere_size n] with x hx
  have h := countingKernel_mass_le x
  rw [hx] at h
  exact_mod_cast h

instance finiteWindowLaw_finite (a b : ℝ) (n : ℕ) : IsFiniteMeasure (S09.finiteWindowLaw a b n) :=
  inferInstanceAs (IsFiniteMeasure ((S09.finiteMarkedLaw n).restrict _))

#print axioms finiteSphereLaw_probability
#print axioms sampling_probability
#print axioms finiteWindowLaw_finite
end CriticalFK.P191
