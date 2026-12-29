import CriticalFK.P1333Bridge

/-! Given integers, discrepancies and lengths, the nuisance words are independent raw words with
prescribed endpoints. Exact identity for the finite completion stage. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1333
open I01

theorem atomic_singleton {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (w : A → ℝ≥0∞) (a : A) : S13.atomicLaw w {a} = w a := by
  rw [S13.atomicLaw, Measure.sum_apply _ (measurableSet_singleton a), tsum_eq_single a]
  · simp
  · intro b hb
    simp [hb]

/-- Endpoint prescribed by the integers. -/
def endOf (c : FiniteChartCode) (Y : F07.IntVec c.firsts) (i : ℕ) : ℤ × ℤ :=
  (firstValue c Y (.sweepLeft i), firstValue c Y (.sweepRight i))

abbrev wordLaw (c : FiniteChartCode) (P : ℝ) (Y : F07.IntVec c.firsts)
    (i : Fin c.key.schema.sweeps) : Measure (List S08.RawMove) :=
  S13.atomicLaw (P1297.sweepWordMass c P Y i)

theorem wordLaw_finite (c : FiniteChartCode) {P : ℝ} (hP : 1 < P) (Y : F07.IntVec c.firsts)
    (i : Fin c.key.schema.sweeps) : IsFiniteMeasure (wordLaw c P Y i) := by
  constructor
  rw [P309.atomicLaw_univ]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun w => ?_)
    (P562.wordEnvelope_sum_ne_top P1298.raw_law P hP).lt_top
  unfold P1297.sweepWordMass P562.wordEnvelope
  split_ifs with h1 h2 h3 h4
  · exact le_self_add
  · exact zero_le
  · exact le_add_left le_rfl
  · exact le_add_left le_rfl
  · exact zero_le
  · exact zero_le

theorem wordLaw_length (c : FiniteChartCode) (P : ℝ) (Y : F07.IntVec c.firsts)
    (i : Fin c.key.schema.sweeps) (hi : ¬ c.sweepRetained i.val) (n : ℕ) :
    (wordLaw c P Y i).restrict {w | w.length = n} =
      S13.positiveCountMass (F05.peelingTime P) n •
        ((S08.rawWordLaw S03.cStar S03.f S03.gTilde n).restrict
          {w | S12.integerEndpoint w = endOf c Y i.val}).map List.ofFn := by
  refine Measure.ext_of_singleton fun w => ?_
  rw [Measure.restrict_apply (measurableSet_singleton w), Measure.smul_apply,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton w),
    Measure.restrict_apply MeasurableSet.of_discrete, smul_eq_mul]
  by_cases hw : w.length = n
  · subst hw
    have e1 : ({w} ∩ {w' : List S08.RawMove | w'.length = w.length}) = {w} := by
      ext w'; simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]⟩⟩
    have e2 : (List.ofFn ⁻¹' {w} : Set (Fin w.length → S08.RawMove)) = {w.get} := by
      ext v; simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro h
        exact List.ofFn_injective (h.trans (List.ofFn_get w).symm)
      · rintro rfl; exact List.ofFn_get w
    have e3 : wordEndpoint w = S12.integerEndpoint w.get := by
      rw [← P1297.wordEndpoint_ofFn, List.ofFn_get]
    rw [e1, e2, atomic_singleton]
    simp only [P1297.sweepWordMass, hi, ite_false, e3]
    by_cases hz : S12.integerEndpoint w.get = endOf c Y i.val
    · rw [inter_eq_left.2 (by simpa using hz), P1297.rawWord_singleton P1298.raw_law,
        List.ofFn_get]
      exact ite_eq_left hz
    · have : ({w.get} ∩ {w | S12.integerEndpoint w = endOf c Y i.val} :
          Set (Fin w.length → S08.RawMove)) = ∅ := by
        ext v; simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq, mem_empty_iff_false,
          iff_false, not_and]
        rintro rfl; exact hz
      rw [this, measure_empty, mul_zero]
      exact ite_eq_right hz
  · have e1 : ({w} ∩ {w' : List S08.RawMove | w'.length = n}) = ∅ := by
      ext w'; simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl; exact hw
    have e2 : (List.ofFn ⁻¹' {w} : Set (Fin n → S08.RawMove)) = ∅ := by
      ext v; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro rfl; exact hw List.length_ofFn
    rw [e1, e2]; simp

/-- A path reading of one word, damped at short durations. -/
def damp (m : ℕ) (P : ℝ) (h : S12.SidePath →ᵇ ℝ) (w : List S08.RawMove) : ℝ :=
  h nilPath + P1298.timeCut m ((w.length : ℝ) / F05.peelingTime P) *
    (h (stepWordPath P w) - h nilPath)

/-- Its mean given length and endpoint. -/
def dampMean (m : ℕ) (P : ℝ) (h : S12.SidePath →ᵇ ℝ) (n : ℕ) (z : ℤ × ℤ) : ℝ :=
  h nilPath + P1298.timeCut m ((n : ℝ) / F05.peelingTime P) * (wordMean P n z h - h nilPath)

theorem word_mean (c : FiniteChartCode) (P : ℝ) (Y : F07.IntVec c.firsts)
    (i : Fin c.key.schema.sweeps) (hi : ¬ c.sweepRetained i.val) (n : ℕ)
    (h : S12.SidePath →ᵇ ℝ) :
    ∫ w in {w | w.length = n}, h (stepWordPath P w) ∂wordLaw c P Y i =
      wordMean P n (endOf c Y i.val) h * (wordLaw c P Y i).real {w | w.length = n} := by
  have := P1297.rawMove_probability P1298.raw_law
  have : IsProbabilityMeasure (S08.rawWordLaw S03.cStar S03.f S03.gTilde n) := by
    unfold S08.rawWordLaw; infer_instance
  have hr := wordLaw_length c P Y i hi n
  let A : Set (Fin n → S08.RawMove) := {w | S12.integerEndpoint w = endOf c Y i.val}
  have hm : (wordLaw c P Y i).real {w | w.length = n} =
      (S13.positiveCountMass (F05.peelingTime P) n).toReal *
        (S08.rawWordLaw S03.cStar S03.f S03.gTilde n).real A := by
    rw [measureReal_def, ← Measure.restrict_apply_univ, hr, Measure.smul_apply,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, smul_eq_mul, ENNReal.toReal_mul]
    rfl
  rw [hr, hm, integral_smul_measure, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable, smul_eq_mul, mul_left_comm]
  congr 1
  unfold wordMean S12.normalizeRestriction
  by_cases h0 : S08.rawWordLaw S03.cStar S03.f S03.gTilde n A = 0
  · rw [measureReal_def, h0, Measure.restrict_eq_zero.2 h0]; simp
  · rw [ite_eq_left (⟨pos_iff_ne_zero.2 h0, measure_lt_top _ _⟩ :
      0 < S08.rawWordLaw S03.cStar S03.f S03.gTilde n A ∧ _ < ⊤),
      integral_smul_measure, smul_eq_mul, measureReal_def, ENNReal.toReal_inv, mul_right_comm,
      inv_mul_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top _ _⟩), one_mul]

theorem damp_mean (c : FiniteChartCode) {P : ℝ} (hP : 1 < P) (Y : F07.IntVec c.firsts)
    (i : Fin c.key.schema.sweeps) (hi : ¬ c.sweepRetained i.val) (n m : ℕ)
    (h : S12.SidePath →ᵇ ℝ) :
    ∫ w in {w | w.length = n}, damp m P h w ∂wordLaw c P Y i =
      dampMean m P h n (endOf c Y i.val) * (wordLaw c P Y i).real {w | w.length = n} := by
  have := wordLaw_finite c hP Y i
  have e : ∫ w in {w | w.length = n}, damp m P h w ∂wordLaw c P Y i =
      ∫ w in {w | w.length = n}, ((h nilPath - P1298.timeCut m ((n : ℝ) / F05.peelingTime P) *
        h nilPath) + P1298.timeCut m ((n : ℝ) / F05.peelingTime P) * h (stepWordPath P w))
        ∂wordLaw c P Y i := by
    refine setIntegral_congr_fun MeasurableSet.of_discrete fun w hw => ?_
    have hw' : w.length = n := hw
    simp only [damp, hw']
    ring
  have hi : Integrable (fun w => h (stepWordPath P w))
      ((wordLaw c P Y i).restrict {w | w.length = n}) :=
    P1298.bdd_integrable _ (measurable_of_countable _) ‖h‖ fun w => h.norm_coe_le_norm _
  rw [e, integral_add (integrable_const _) (hi.const_mul _), integral_const_mul,
    word_mean c P Y i ‹_› n h, setIntegral_const, smul_eq_mul]
  unfold dampMean
  ring

end CriticalFK.P1333
