import CriticalFK.P659Starts

/-! The code marginal of the freely mixed Palm experiment. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P659
open I01 S03 ST1

theorem seeds_probability : IsProbabilityMeasure seedsLaw := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  unfold seedsLaw
  infer_instance

theorem weighted_map_atom {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass B] (μ : Measure A) (w : A → ℝ≥0∞)
    (g : A → B) (hg : Measurable g) (b : B) :
    ((μ.withDensity w).map g) {b} =
      ∫⁻ x, w x * Measure.dirac (g x) {b} ∂μ := by
  rw [Measure.map_apply hg (measurableSet_singleton b),
    withDensity_apply _ (hg (measurableSet_singleton b)),
    ← lintegral_indicator (hg (measurableSet_singleton b))]
  apply lintegral_congr
  intro x
  by_cases h : g x = b <;> simp [Measure.dirac_apply,indicator,h]

theorem finite_weighted_atom (hr : S03.U3_ring) (P : ℝ) (k : ℕ)
    (c : P191.CutCode) :
    (∫⁻ z : FiniteSample k × Flag (ST4.size k),
      palmWeight P ⟨k,z⟩ * Measure.dirac (readCode ⟨k,z⟩) {c}
      ∂(finiteLaw k).prod Measure.count) =
        cutBias P (k+1) c * P191.fillingIntensity (k+1) {c} := by
  have : IsProbabilityMeasure seedsLaw := seeds_probability
  have hm : Measurable (fun z : FiniteSample k × Flag (ST4.size k) =>
      palmWeight P ⟨k,z⟩ * Measure.dirac (readCode ⟨k,z⟩) {c}) :=
    ((palmWeight_measurable P).comp (P191.measurable_sigma_in k)).mul
      ((measurable_of_countable (fun d : P191.CutCode => Measure.dirac d {c})).comp
        (readCode_measurable.comp (P191.measurable_sigma_in k)))
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_count,tsum_fintype]
  simp_rw [sum_weighted_starts hr]
  let G : ST1.Sample (ST4.size k) → ℝ≥0∞ := fun y =>
    ∑ L : Interface (representative y.1).1.val (representative y.1).2, P191.cutLaw y.1 L {c}
  have hG : Measurable G := P191.measurable_class
    (fun M => ∑ L : Interface (representative M).1.val
      (representative M).2, P191.cutLaw M L {c})
  change (∫⁻ y, cutBias P (k+1) c * G y.1 ∂(sampleMeasure (ST4.size k)).prod seedsLaw) = _
  have hm2 : Measurable (fun y : ST1.Sample (ST4.size k) × Seeds =>
      cutBias P (k+1) c * G y.1) := measurable_const.mul (hG.comp measurable_fst)
  rw [lintegral_prod _ hm2.aemeasurable]
  simp only [lintegral_const,measure_univ,mul_one]
  rw [lintegral_const_mul _ hG]
  congr 1
  have hi := congrArg (fun μ : Measure P191.CutCode => μ {c})
    (P191.cut_intensity (n := ST4.size k) hr)
  rw [Measure.bind_apply .of_discrete
    (P191.measurable_class (fun M => ∑ L, P191.cutLaw M L)).aemeasurable] at hi
  simpa [Measure.finsetSum_apply,ST4.size,G] using hi

/-- The Palm weight and the exact ring prefactor cancel as measures. -/
theorem weighted_readCode (hr : S03.U3_ring) (P : ℝ) :
    ((palmSource.withDensity (palmWeight P)).map readCode) = codeIntensity P := by
  rw [← sum_biasedIntensity P]
  apply Measure.ext_of_singleton
  intro c
  rw [weighted_map_atom _ _ _ readCode_measurable, palmSource,
    lintegral_sum_measure,Measure.sum_apply _ .of_discrete]
  apply tsum_congr
  intro k
  have hm : Measurable (fun z : PalmSample =>
      palmWeight P z * Measure.dirac (readCode z) {c}) :=
    (palmWeight_measurable P).mul
      ((measurable_of_countable (fun d : P191.CutCode => Measure.dirac d {c})).comp readCode_measurable)
  rw [lintegral_map hm (P191.measurable_sigma_in k), finite_weighted_atom hr,
    withDensity_apply _ .of_discrete, lintegral_singleton]

theorem palmWeight_mass (hr : S03.U3_ring) (P : ℝ) :
    ∫⁻ x, palmWeight P x ∂palmSource = codeIntensity P univ := by
  have h := congrArg (fun μ : Measure P191.CutCode => μ univ) (weighted_readCode hr P)
  rw [Measure.map_apply readCode_measurable MeasurableSet.univ,
    preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  exact h

/-- The code of the actual cut has the asserted normalized mixed law. -/
theorem pairLaw_readCode (hr : S03.U3_ring) (P : ℝ) :
    (pairLaw P).map readCode = S48.mixedCode P := by
  unfold pairLaw S15.weightedPrototype
  rw [Measure.map_smul _ readCode_measurable.aemeasurable,
    weighted_readCode hr,palmWeight_mass hr]
  rfl

theorem pairLaw_probability (hr : S03.U3_ring) {P : ℝ} (hP : 0 < P) :
    IsProbabilityMeasure (pairLaw P) := by
  have h := (mixedCode_probability hr hP).measure_univ
  rw [← pairLaw_readCode hr P,Measure.map_apply readCode_measurable MeasurableSet.univ,
    preimage_univ] at h
  exact ⟨h⟩

end CriticalFK.P659

#print axioms CriticalFK.P659.pairLaw_readCode
#print axioms CriticalFK.P659.pairLaw_probability
