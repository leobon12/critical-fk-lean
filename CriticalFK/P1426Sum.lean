import CriticalFK.P1426Kernel

/-! The nuisance sweep summed over its length, written as an integral over the duration. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1426
open I01

/-- The image of the half-line under t ↦ ⌊T t⌋ is counting measure over T. -/
theorem map_floor {T : ℝ} (hT : 0 < T) :
    (volume.restrict (Ici (0:ℝ))).map (fun t => ⌊T * t⌋₊) =
      ENNReal.ofReal T⁻¹ • Measure.count := by
  refine Measure.ext_of_singleton fun n => ?_
  have hm : Measurable fun t : ℝ => ⌊T * t⌋₊ := by fun_prop
  rw [Measure.map_apply hm (measurableSet_singleton n),
    Measure.restrict_apply (hm (measurableSet_singleton n))]
  have e : (fun t : ℝ => ⌊T * t⌋₊) ⁻¹' {n} ∩ Ici 0 = Ico ((n : ℝ) / T) (((n : ℝ) + 1) / T) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ici, mem_Ico,
      div_le_iff₀ hT, lt_div_iff₀ hT, mul_comm t T]
    constructor
    · rintro ⟨h, h0⟩
      exact (Nat.floor_eq_iff (by positivity)).1 h
    · intro h
      have h0 : 0 ≤ T * t := n.cast_nonneg.trans h.1
      exact ⟨(Nat.floor_eq_iff h0).2 h, nonneg_of_mul_nonneg_right h0 hT⟩
  rw [e, Real.volume_Ico, Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
  congr 1
  field_simp; ring

theorem floor_integral {T : ℝ} (hT : 0 < T) {h : ℕ → ℝ} (hh : Summable h) :
    ∫ t in Ici (0:ℝ), h ⌊T * t⌋₊ = T⁻¹ * ∑' n, h n := by
  have hm : Measurable fun t : ℝ => ⌊T * t⌋₊ := by fun_prop
  rw [← integral_map (φ := fun t : ℝ => ⌊T * t⌋₊) (f := h) hm.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable, map_floor hT, integral_smul_measure,
    integral_countable (integrable_count_iff.2 hh.norm), ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  congr 1
  refine tsum_congr fun n => ?_
  rw [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]

/-- The factor of all words of length n. -/
def lengthMass (m : ℕ) (P : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (P ^ 2 / F05.peelingTime P) * S13.positiveCountMass (F05.peelingTime P) n *
    ENNReal.ofReal (P1298.timeCut m ((n : ℝ) / F05.peelingTime P))

theorem lengthMass_ne_top (m : ℕ) (P : ℝ) (n : ℕ) : lengthMass m P n ≠ ⊤ := by
  unfold lengthMass S13.positiveCountMass
  split_ifs
  · simp
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top

theorem restrict_normalize {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A : Set X) : μ.restrict A = μ A • S12.normalizeRestriction μ A := by
  unfold S12.normalizeRestriction
  by_cases h : μ A = 0
  · rw [h, zero_smul, Measure.restrict_eq_zero.2 h]
  · rw [ite_eq_left ⟨pos_iff_ne_zero.2 h, measure_lt_top _ _⟩, smul_smul,
      ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_smul]

theorem rawWord_probability (n : ℕ) :
    IsProbabilityMeasure (S08.rawWordLaw S03.cStar S03.f S03.gTilde n) := by
  have := P1297.rawMove_probability P1298.raw_law
  unfold S08.rawWordLaw; infer_instance

theorem endpoint_eq (n : ℕ) (z : ℤ × ℤ) : S12.endpointLaw n {z} =
    S08.rawWordLaw S03.cStar S03.f S03.gTilde n {w | S12.integerEndpoint w = z} := by
  rw [S12.endpointLaw, Measure.map_apply Measurable.of_discrete (measurableSet_singleton z)]
  rfl

/-- Exact decomposition of the sweep over its length. -/
theorem layer_eq (m : ℕ) (P : ℝ) (z : ℤ × ℤ) :
    P1298.sweepLayer m P z = Measure.sum fun n : ℕ =>
      (lengthMass m P n * S12.endpointLaw n {z}) •
        (wordPath P n z).map fun p => ((n : ℝ) / F05.peelingTime P, p) := by
  refine Measure.ext fun S hS => ?_
  rw [P1298.sweepLayer, Measure.sum_apply _ hS, Measure.sum_apply _ hS,
    ← List.equivSigmaTuple.symm.tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  have := rawWord_probability n
  let φ : (Fin n → S08.RawMove) → ℝ × S12.SidePath := fun w =>
    ((n : ℝ) / F05.peelingTime P, stepWordPath P (List.ofFn w))
  have hpair : Measurable fun p : S12.SidePath => ((n : ℝ) / F05.peelingTime P, p) :=
    measurable_const.prodMk measurable_id
  have e : (lengthMass m P n * S12.endpointLaw n {z}) •
        (wordPath P n z).map (fun p => ((n : ℝ) / F05.peelingTime P, p)) =
      lengthMass m P n • ((S08.rawWordLaw S03.cStar S03.f S03.gTilde n).restrict
        {w | S12.integerEndpoint w = z}).map φ := by
    rw [wordPath, Measure.map_map hpair (measurable_of_countable _), mul_smul, endpoint_eq,
      restrict_normalize, Measure.map_smul _ (measurable_of_countable φ).aemeasurable]
    rfl
  rw [e, Measure.smul_apply, Measure.map_apply (measurable_of_countable _) hS,
    Measure.restrict_apply MeasurableSet.of_discrete, smul_eq_mul,
    ← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  have e1 : List.equivSigmaTuple.symm (⟨n, w⟩ : Σ n, Fin n → S08.RawMove) = List.ofFn w := rfl
  rw [e1, P1297.wordEndpoint_ofFn, List.length_ofFn, Measure.smul_apply,
    Measure.dirac_apply' _ hS, smul_eq_mul]
  by_cases hz : S12.integerEndpoint w = z
  · by_cases hw : φ w ∈ S
    · rw [indicator_of_mem (show w ∈ φ ⁻¹' S ∩ {w | S12.integerEndpoint w = z} from ⟨hw, hz⟩),
        indicator_of_mem (show ((n : ℝ) / F05.peelingTime P, stepWordPath P (List.ofFn w)) ∈ S
          from hw), ite_eq_left hz, P1297.rawWord_singleton P1298.raw_law, lengthMass]
      simp only [Pi.one_apply, mul_one]
      ring
    · rw [indicator_of_notMem (s := φ ⁻¹' S ∩ {w | S12.integerEndpoint w = z}) (fun h => hw h.1),
        indicator_of_notMem
        (show ((n : ℝ) / F05.peelingTime P, stepWordPath P (List.ofFn w)) ∉ S from hw)]
      simp
  · rw [indicator_of_notMem (s := φ ⁻¹' S ∩ {w | S12.integerEndpoint w = z}) (fun h => hz h.2),
      ite_eq_right hz]
    simp

theorem timeCut_zero_right {m : ℕ} {t : ℝ} (h : 2 * ((m : ℝ) + 1) ≤ t) :
    P1298.timeCut m t = 0 := by
  have : 2 ≤ t / ((m : ℝ) + 1) := (le_div_iff₀ (by positivity)).2 h
  rw [P1298.timeCut, max_eq_left (a := (0:ℝ)) (b := min 1 (2 - t / ((m : ℝ) + 1)))
    ((min_le_right _ _).trans (by linarith)), mul_zero]

theorem lengthMass_support (m : ℕ) {P : ℝ} (hP : 1 < P) {n : ℕ}
    (h : 2 * ((m : ℝ) + 1) * F05.peelingTime P ≤ n) : lengthMass m P n = 0 := by
  rw [lengthMass, timeCut_zero_right ((le_div_iff₀ (P33.peelingTime_pos hP)).2 h)]
  simp

theorem endpoint_le_one (n : ℕ) (z : ℤ × ℤ) : S12.endpointLaw n {z} ≤ 1 := by
  have := rawWord_probability n
  rw [endpoint_eq]; exact prob_le_one

theorem layer_finite (m : ℕ) {P : ℝ} (hP : 1 < P) (z : ℤ × ℤ) :
    IsFiniteMeasure (P1298.sweepLayer m P z) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * ((m : ℝ) + 1) * F05.peelingTime P)
  constructor
  rw [layer_eq, Measure.sum_apply _ MeasurableSet.univ, tsum_eq_sum (s := Finset.range N)]
  · refine ENNReal.sum_lt_top.2 fun n _ => ?_
    have := (wordPath_mass P n z).1
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (lengthMass_ne_top m P n).lt_top
      ((endpoint_le_one n z).trans_lt ENNReal.one_lt_top)) (measure_lt_top _ _)
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [lengthMass_support m hP (hN.trans (by exact_mod_cast hn))]
    simp

/-- The integrand of the sweep at length n: duration weight, cutoff, endpoint, path mean. -/
def lengthTerm (m : ℕ) (P : ℝ) (z : ℤ × ℤ) (f : Test) (n : ℕ) : ℝ :=
  (if n = 0 then 0 else Real.exp (-((n : ℝ) / F05.peelingTime P - 1) ^ 2 / 2)) *
    P1298.timeCut m ((n : ℝ) / F05.peelingTime P) * (P ^ 2 * (S12.endpointLaw n {z}).toReal) *
      wordTest P n z f

theorem layer_integral (m : ℕ) {P : ℝ} (hP : 1 < P) (z : ℤ × ℤ) (f : Test) :
    ∫ u, f u ∂P1298.sweepLayer m P z =
      ∫ t in Ici (0:ℝ), lengthTerm m P z f (S12.stepCount P t) := by
  have hT := P33.peelingTime_pos hP
  have hfin := layer_finite m hP z
  have hi : Integrable (fun u => f u) (P1298.sweepLayer m P z) := f.integrable _
  have hsum : Summable (lengthTerm m P z f) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (2 * ((m : ℝ) + 1) * F05.peelingTime P)
    refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn => ?_
    rw [Finset.mem_range, not_lt] at hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [lengthTerm, timeCut_zero_right ((le_div_iff₀ hT).2 (hN.trans hn'))]
    simp
  change _ = ∫ t in Ici (0:ℝ), lengthTerm m P z f ⌊F05.peelingTime P * t⌋₊
  rw [floor_integral hT hsum, ← tsum_mul_left]
  rw [layer_eq] at hi ⊢
  rw [integral_sum_measure hi]
  refine tsum_congr fun n => ?_
  have hpair : Measurable fun p : S12.SidePath => ((n : ℝ) / F05.peelingTime P, p) :=
    measurable_const.prodMk measurable_id
  rw [integral_smul_measure, integral_map hpair.aemeasurable
    f.continuous.measurable.aestronglyMeasurable, ENNReal.toReal_mul, smul_eq_mul]
  have e : (lengthMass m P n).toReal = (F05.peelingTime P)⁻¹ * (P ^ 2 *
      ((if n = 0 then 0 else Real.exp (-((n : ℝ) / F05.peelingTime P - 1) ^ 2 / 2)) *
        P1298.timeCut m ((n : ℝ) / F05.peelingTime P))) := by
    unfold lengthMass S13.positiveCountMass
    split_ifs
    · simp
    · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (P1298.timeCut_mem m _).1]
      ring
  rw [e, lengthTerm, wordTest]
  ring

end CriticalFK.P1426
