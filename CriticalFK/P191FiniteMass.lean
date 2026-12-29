import CriticalFK.P191Probability
import CriticalFK.P84Ring
import CriticalFK.P85Loops
import CriticalFK.S03StatementsRings

/-! The mass of the finite window. The two sides of a loop have the same law of perimeters, so the
fair side can be replaced by the blue one. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P191
open ST1 FiniteModel S03

variable {n : ℕ+}

/-- Counting by types: both perimeters are below `4n+1`. -/
theorem sum_by_type (M : ST1.F n) (g : ℕ → ℕ → ℝ) :
    ∑ L : Interface (representative M).1.val (representative M).2,
      g (bluePerimeter (representative M) L) (redPerimeter (representative M) L) =
    ∑ k ∈ Finset.range (4 * (n : ℕ) + 1), ∑ l ∈ Finset.range (4 * (n : ℕ) + 1),
      g k l * loopTypeCount k l M := by
  have hle (s : Finset (Flag n)) : s.card / 2 ∈ Finset.range (4 * (n : ℕ) + 1) := by
    have := Finset.card_le_univ s
    rw [P84.flag_card] at this
    exact Finset.mem_range.2 (by omega)
  have e (L : Interface (representative M).1.val (representative M).2) :
      g (bluePerimeter (representative M) L) (redPerimeter (representative M) L) =
      ∑ k ∈ Finset.range (4 * (n : ℕ) + 1), ∑ l ∈ Finset.range (4 * (n : ℕ) + 1),
        if bluePerimeter (representative M) L = k ∧ redPerimeter (representative M) L = l
        then g k l else 0 := by
    rw [Finset.sum_eq_single_of_mem _ (hle _) (fun k _ hk => Finset.sum_eq_zero fun l _ =>
        ite_eq_right fun h => hk h.1.symm),
      Finset.sum_eq_single_of_mem _ (hle _) (fun l _ hl => ite_eq_right fun h => hl h.2.symm)]
    exact (ite_eq_left ⟨rfl, rfl⟩).symm
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

theorem integral_by_type (g : ℕ → ℕ → ℝ) :
    ∫ M, (∑ L : Interface (representative M).1.val (representative M).2,
      g (bluePerimeter (representative M) L) (redPerimeter (representative M) L))
        ∂finiteModelMeasure n =
    ∑ k ∈ Finset.range (4 * (n : ℕ) + 1), ∑ l ∈ Finset.range (4 * (n : ℕ) + 1),
      g k l * ∫ M, (loopTypeCount k l M : ℝ) ∂finiteModelMeasure n := by
  simp_rw [sum_by_type]
  rw [integral_finsetSum _ fun k _ => Integrable.of_finite]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => Integrable.of_finite]
  exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _

theorem constrained_swap (m k l : ℕ) (hk : SFinite (criticalDisk k)) (hl : SFinite (criticalDisk l)) :
    constrainedPair m k l univ = constrainedPair m l k univ := by
  have hm : MeasurableSet (volumeConstraint m k l) := .of_discrete
  rw [constrainedPair, constrainedPair, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    independentDisks, independentDisks, ← Measure.prod_swap,
    Measure.map_apply measurable_swap hm]
  congr 1
  ext D
  simp only [volumeConstraint, remainingVolume, mem_ofPred_eq, mem_preimage, Prod.fst_swap,
    Prod.snd_swap]
  constructor <;> intro h <;> linarith

theorem expected_symm (m k l : ℕ) (hk : SFinite (criticalDisk k)) (hl : SFinite (criticalDisk l)) :
    expectedRingCount m k l = expectedRingCount m l k := by
  have hr : ringKernel k l = ringKernel l k := by
    unfold ringKernel
    rw [Nat.add_comm l k, Nat.choose_symm_add]
  unfold expectedRingCount ringPrefactor
  rw [constrained_swap m k l hk hl, hr, Nat.add_comm l k]
  ring

/-- The two sides of the loops have the same intensity of perimeters. -/
theorem side_symmetry (h1 : CriticalFK.S03.U3_ring) (hs : ∀ k, SFinite (criticalDisk k))
    (g : ℕ → ℝ) (h0 : g 0 = 0) :
    ∫ M, (∑ L : Interface (representative M).1.val (representative M).2,
      g (redPerimeter (representative M) L)) ∂finiteModelMeasure n =
    ∫ M, (∑ L : Interface (representative M).1.val (representative M).2,
      g (bluePerimeter (representative M) L)) ∂finiteModelMeasure n := by
  rw [integral_by_type (fun _ l => g l), integral_by_type (fun k _ => g k), Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hkl : 0 < k + l
  · rw [h1.2.1 n k l hkl, h1.2.1 n l k (by omega), expected_symm _ l k (hs l) (hs k)]
  · obtain rfl : k = 0 := by omega
    simp [h0]

/-- Integrals over the sampled map which only read the class. -/
theorem lintegral_sample (G : ST1.F n → ℝ) (hG : ∀ M, 0 ≤ G M) :
    ∫⁻ y, ENNReal.ofReal (G y.1) ∂sampleMeasure n =
      ENNReal.ofReal (∫ M, G M ∂finiteModelMeasure n) := by
  have hm : Measurable (fun y : Sample n => ENNReal.ofReal (G y.1)) := by
    apply measurable_sigma_out
    intro c
    exact (measurable_const : Measurable
      fun _ : MarkTriple (representative c).1.val => ENNReal.ofReal (G c))
  have hZ : (0 : ℝ) < partitionFunction n := by exact_mod_cast partitionFunction_pos n
  rw [P84.model_integral, sampleMeasure, lintegral_finsetSum_measure, Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg fun M _ => by have := hG M; positivity]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lintegral_smul_measure, lintegral_map hm (measurable_sigma_in c)]
  simp only [lintegral_const, measure_univ, mul_one, smul_eq_mul]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos hZ, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv,
    ← mul_assoc, mul_comm (_ : ℝ≥0∞)⁻¹]

theorem measurable_window (a b : ℝ) : MeasurableSet {x : S09.FiniteMarked |
    a ≤ S09.markedDegree x / S03.B x.1.1 ∧ S09.markedDegree x / S03.B x.1.1 ≤ b} := by
  have hm : Measurable (fun x : S09.FiniteMarked => (S09.markedDegree x : ℝ) / S03.B x.1.1) :=
    measurable_of_code _ fun _ _ _ _ _ _ => rfl
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

/-- Indicator of the window, as a test on perimeters. -/
def windowTest (a b s : ℝ) : ℝ := if a ≤ s ∧ s ≤ b then 1 else 0

theorem windowTest_nonneg (a b s : ℝ) : 0 ≤ windowTest a b s := by
  unfold windowTest; split_ifs <;> norm_num

theorem countingKernel_window (a b : ℝ) (x : S09.FiniteSample) :
    countingKernel x {x | a ≤ S09.markedDegree x / S03.B x.1.1 ∧
      S09.markedDegree x / S03.B x.1.1 ≤ b} =
    ENNReal.ofReal (∑ L : Interface (representative x.2.1).1.val (representative x.2.1).2,
      (windowTest a b (bluePerimeter (representative x.2.1) L / B x.1) / 2 +
        windowTest a b (redPerimeter (representative x.2.1) L / B x.1) / 2)) := by
  have hm : Measurable (fun p : S09.SourceLoop x × Bool => (⟨x, p⟩ : S09.FiniteMarked)) :=
    symm_measurable.comp (insertLoop_measurable x)
  change Measure.map (fun p : S09.SourceLoop x × Bool => (⟨x, p⟩ : S09.FiniteMarked)) _ _ = _
  rw [Measure.map_apply hm (measurable_window a b), Measure.prod_apply (hm (measurable_window a b)),
    lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg fun L _ => by
      have := windowTest_nonneg a b (bluePerimeter (representative x.2.1) L / B x.1)
      have := windowTest_nonneg a b (redPerimeter (representative x.2.1) L / B x.1)
      positivity]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [lintegral_dirac]
  have half (t : ℝ) : ENNReal.ofReal (windowTest a b t / 2) =
      (1 / 2 : ℝ≥0∞) * (if a ≤ t ∧ t ≤ b then 1 else 0) := by
    unfold windowTest
    split_ifs
    · rw [ENNReal.ofReal_div_of_pos two_pos]; simp
    · simp
  rw [ENNReal.ofReal_add (by have := windowTest_nonneg a b (bluePerimeter (representative x.2.1) L / B x.1); positivity)
    (by have := windowTest_nonneg a b (redPerimeter (representative x.2.1) L / B x.1); positivity), half, half]
  simp only [S08.fairSide, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply, indicator_apply, mem_preimage, mem_ofPred_eq, S09.markedDegree,
    Pi.one_apply]
  rfl

/-- The mass of the finite window is the blue intensity of the window. -/
theorem finiteWindow_mass (h1 : CriticalFK.S03.U3_ring) (hs : ∀ k, SFinite (criticalDisk k))
    {a b : ℝ} (ha : 0 < a) (m : ℕ) :
    S09.finiteWindowLaw a b m univ =
      ENNReal.ofReal (loopIntensity (m + 1) (fun p => windowTest a b p.1)) := by
  rw [S09.finiteWindowLaw, Measure.restrict_apply_univ, S09.finiteMarkedLaw,
    Measure.bind_apply (measurable_window a b) countingKernel_measurable.aemeasurable,
    loopIntensity, dite_eq_left (Nat.succ_pos m)]
  set N : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
  have hf : Measurable (fun x : S09.FiniteSample => countingKernel x {x |
      a ≤ S09.markedDegree x / S03.B x.1.1 ∧ S09.markedDegree x / S03.B x.1.1 ≤ b}) :=
    (Measure.measurable_coe (measurable_window a b)).comp countingKernel_measurable
  change ∫⁻ x, countingKernel x _ ∂(sampleMeasure N).map (Sigma.mk N) = _
  rw [lintegral_map hf (measurable_sigma_in N)]
  simp_rw [countingKernel_window]
  rw [lintegral_sample (n := N) (fun M => ∑ L : Interface (representative M).1.val (representative M).2,
      (windowTest a b (bluePerimeter (representative M) L / B N) / 2 +
        windowTest a b (redPerimeter (representative M) L / B N) / 2))
    fun M => Finset.sum_nonneg fun L _ => by
      have := windowTest_nonneg a b (bluePerimeter (representative M) L / B N)
      have := windowTest_nonneg a b (redPerimeter (representative M) L / B N)
      positivity]
  congr 1
  simp_rw [Finset.sum_add_distrib]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    side_symmetry h1 hs (fun k => windowTest a b (k / B N) / 2) (by simp [windowTest, not_le.2 ha])]
  simp_rw [← Finset.sum_div]
  rw [integral_div, add_halves]
  rfl

#print axioms finiteWindow_mass
end CriticalFK.P191
