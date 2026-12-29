import CriticalFK.P1333Record
import CriticalFK.P163WeakTransfer

/-! Damped path readings of the finite record, their exact scalar means, and the limit of these
means along the scalar limit law. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1333
open I01

/-- Lattice point next to P z. -/
def nearest (P : ℝ) (z : ℝ × ℝ) : ℤ × ℤ := (round (P * z.1), round (P * z.2))

theorem nearest_scaled {P : ℝ} (hP : 0 < P) (z : ℤ × ℤ) :
    nearest P (S12.scaledEndpoint P z) = z := by
  unfold nearest S12.scaledEndpoint
  dsimp only
  rw [mul_div_cancel₀ _ hP.ne', mul_div_cancel₀ _ hP.ne', round_intCast, round_intCast]

theorem nearest_tendsto {P : ℕ → ℝ} (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop)
    {z : ℕ → ℝ × ℝ} {z₀ : ℝ × ℝ} (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun j => S12.scaledEndpoint (P j) (nearest (P j) (z j))) atTop (𝓝 z₀) := by
  have key : ∀ (x : ℕ → ℝ) (x₀ : ℝ), Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun j => (round (P j * x j) : ℝ) / P j) atTop (𝓝 x₀) := by
    intro x x₀ hx
    have h1 : Tendsto (fun j => (round (P j * x j) : ℝ) / P j - x j) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j => ?_) (tendsto_inv_atTop_zero.comp hP)
      have hp : 0 < P j := by linarith [hP1 j]
      have e : (round (P j * x j) : ℝ) / P j - x j =
          (round (P j * x j) - P j * x j) / P j := by field_simp
      rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hp, Function.comp, div_eq_mul_inv]
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [abs_sub_comm]
      linarith [abs_sub_round (P j * x j)]
    simpa using h1.add hx
  exact (key _ _ ((continuous_fst.tendsto z₀).comp hz)).prodMk_nhds
    (key _ _ ((continuous_snd.tendsto z₀).comp hz))

abbrev ScalarTest (c : FiniteChartCode) := P1297.ScalarRecord c →ᵇ ℝ

def pathTest (c : FiniteChartCode) (m : ℕ) (g : ScalarTest c) (h : WordTests c)
    (x : P1297.ScalarRecord c × FreePaths c) : ℝ :=
  g x.1 * ∏ i : Fin c.key.schema.sweeps, if c.sweepRetained i.val then h i nilPath else
    h i nilPath + P1298.timeCut m (duration c x.1 i.val) * (h i (x.2 i) - h i nilPath)

def scalarMean (c : FiniteChartCode) (m : ℕ) (P : ℝ) (g : ScalarTest c) (h : WordTests c)
    (s : P1297.ScalarRecord c) : ℝ :=
  g s * ∏ i : Fin c.key.schema.sweeps, if c.sweepRetained i.val then h i nilPath else
    h i nilPath + P1298.timeCut m (duration c s i.val) *
      (wordMean P (S12.stepCount P (duration c s i.val)) (nearest P (endpoints c s i.val)) (h i) -
        h i nilPath)

def limitMean (c : FiniteChartCode) (m : ℕ) (g : ScalarTest c) (h : WordTests c)
    (s : P1297.ScalarRecord c) : ℝ :=
  g s * ∏ i : Fin c.key.schema.sweeps, if c.sweepRetained i.val then h i nilPath else
    h i nilPath + P1298.timeCut m (duration c s i.val) *
      (bridgeMean (duration c s i.val) (endpoints c s i.val) (h i) - h i nilPath)

theorem pathTest_continuous (c : FiniteChartCode) (m : ℕ) (g : ScalarTest c) (h : WordTests c) :
    Continuous (pathTest c m g h) := by
  refine (g.continuous.comp continuous_fst).mul (continuous_finsetProd _ fun i _ => ?_)
  split_ifs
  · exact continuous_const
  · exact continuous_const.add (((P1298.timeCut_continuous m).comp
      ((duration_continuous c _).comp continuous_fst)).mul
        (((h i).continuous.comp ((continuous_apply i).comp continuous_snd)).sub continuous_const))

def testBound (c : FiniteChartCode) (g : ScalarTest c) (h : WordTests c) : ℝ :=
  ‖g‖ * ∏ i, (1 + ‖h i‖)

theorem mul_prod_le (c : FiniteChartCode) (g : ScalarTest c) (h : WordTests c)
    (s : P1297.ScalarRecord c) (x : Fin c.key.schema.sweeps → ℝ) (hx : ∀ i, |x i| ≤ ‖h i‖) :
    |g s * ∏ i : Fin c.key.schema.sweeps, if c.sweepRetained i.val then h i nilPath else x i| ≤
      testBound c g h := by
  rw [abs_mul]
  exact mul_le_mul (g.norm_coe_le_norm s) (prod_le c h x hx) (abs_nonneg _) (norm_nonneg _)

theorem pathTest_le (c : FiniteChartCode) (m : ℕ) (g : ScalarTest c) (h : WordTests c)
    (x : P1297.ScalarRecord c × FreePaths c) : |pathTest c m g h x| ≤ testBound c g h :=
  mul_prod_le c g h _ _ fun i => damp_le m (h i) _ ((h i).norm_coe_le_norm _) _

theorem scalarMean_le (c : FiniteChartCode) (m : ℕ) (P : ℝ) (g : ScalarTest c) (h : WordTests c)
    (s : P1297.ScalarRecord c) : |scalarMean c m P g h s| ≤ testBound c g h :=
  mul_prod_le c g h _ _ fun i => damp_le m (h i) _ (wordMean_le _ _ _ _) _

theorem scalarMean_measurable (c : FiniteChartCode) (m : ℕ) (P : ℝ) (g : ScalarTest c)
    (h : WordTests c) : Measurable (scalarMean c m P g h) := by
  refine g.continuous.measurable.mul (Finset.measurable_fun_prod _ fun i _ => ?_)
  split_ifs
  · exact measurable_const
  · have hd := (duration_continuous c i.val).measurable
    have he := (endpoints_continuous c i.val).measurable
    have hk : Measurable fun s => (S12.stepCount P (duration c s i.val),
        nearest P (endpoints c s i.val)) := by
      have hro : Measurable (round : ℝ → ℤ) := by
        rw [show (round : ℝ → ℤ) = fun x => ⌊x + 1 / 2⌋ from funext round_eq]
        exact Int.measurable_floor.comp (measurable_id.add_const _)
      refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
      · exact Nat.measurable_floor.comp (hd.const_mul _)
      · exact hro.comp (he.fst.const_mul P)
      · exact hro.comp (he.snd.const_mul P)
    have hw : Measurable fun s => wordMean P (S12.stepCount P (duration c s i.val))
        (nearest P (endpoints c s i.val)) (h i) :=
      (measurable_of_countable fun k : ℕ × ℤ × ℤ => wordMean P k.1 k.2 (h i)).comp hk
    exact measurable_const.add ((((P1298.timeCut_continuous m).measurable.comp hd)).mul
      (hw.sub measurable_const))

/-- The scalar means converge along every convergent sequence of scalar records. -/
theorem scalarMean_tendsto (c : FiniteChartCode) (m : ℕ) (g : ScalarTest c) (h : WordTests c)
    {P : ℕ → ℝ} (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop)
    {s : ℕ → P1297.ScalarRecord c} {s₀ : P1297.ScalarRecord c} (hs : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun j => scalarMean c m (P j) g h (s j)) atTop (𝓝 (limitMean c m g h s₀)) := by
  refine ((g.continuous.tendsto s₀).comp hs).mul (tendsto_finsetProd _ fun i _ => ?_)
  split_ifs
  · exact tendsto_const_nhds
  · have hd := ((duration_continuous c i.val).tendsto s₀).comp hs
    have he := ((endpoints_continuous c i.val).tendsto s₀).comp hs
    have ht := ((P1298.timeCut_continuous m).tendsto _).comp hd
    refine tendsto_const_nhds.add ?_
    rcases lt_or_ge 0 (duration c s₀ i.val) with h0 | h0
    · exact ht.mul ((wordMean_tendsto hP1 hP h0 hd (nearest_tendsto hP1 hP he) (h i)).sub
        tendsto_const_nhds)
    · rw [timeCut_zero m h0] at ht ⊢
      rw [zero_mul]
      refine squeeze_zero_norm (a := fun j => |P1298.timeCut m (duration c (s j) i.val)| *
        (‖h i‖ + ‖h i‖)) (fun j => ?_) ?_
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add (wordMean_le _ _ _ _) ((h i).norm_coe_le_norm _))) (abs_nonneg _)
      · simpa using ht.abs.mul_const (‖h i‖ + ‖h i‖)

theorem limitMean_measurable (c : FiniteChartCode) (m : ℕ) (g : ScalarTest c)
    (h : WordTests c) : Measurable (limitMean c m g h) := by
  have hP : Tendsto (fun j : ℕ => (j : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine measurable_of_tendsto_metrizable
    (fun j : ℕ => scalarMean_measurable c m ((j : ℝ) + 2) g h) ?_
  exact tendsto_pi_nhds.2 fun s => scalarMean_tendsto c m g h
    (fun j => by have : (0:ℝ) ≤ j := j.cast_nonneg; linarith) hP tendsto_const_nhds

/-- Bounded readings with the same mean over every completion stage have the same mean. -/
theorem record_compare (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b))
    (X Y : ChartRecord c → ℝ) (hX : Measurable X) (hY : Measurable Y) (C : ℝ)
    (hXC : ∀ e, |X e| ≤ C) (hYC : ∀ e, |Y e| ≤ C)
    (h : ∀ a u, ∫ n, X (recordOf c P r ((a,n),u)) ∂nuisanceLaw c P a =
      ∫ n, Y (recordOf c P r ((a,n),u)) ∂nuisanceLaw c P a) :
    ∫ e, X e ∂completedRecordLaw c P r = ∫ e, Y e ∂completedRecordLaw c P r := by
  have := fun b => P1298.blockLaw_probability c b P
  have := P562.blockSeedsLaw_probability
  have := P562.nuisanceKernel_markov c P
  have := P1297.completedReference_probability c P
  have hrec := P562.recordOf_measurable hB c P r hr
  have key : ∀ Z : ChartRecord c → ℝ, Measurable Z → (∀ e, |Z e| ≤ C) →
      ∫ e, Z e ∂completedRecordLaw c P r =
        ∫ u, ∫ a, ∫ n, Z (recordOf c P r ((a,n),u)) ∂nuisanceLaw c P a
          ∂(Measure.pi fun b => referenceBlockLaw c b P)
          ∂(Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) := by
    intro Z hZ hC
    unfold completedRecordLaw
    have hi : Integrable (fun z => Z (recordOf c P r z)) ((completedReferenceLaw c P).prod
        (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw)) :=
      P1298.bdd_integrable _ (hZ.comp hrec) C fun z => hC _
    rw [integral_map hrec.aemeasurable hZ.aestronglyMeasurable, integral_prod_symm _ hi]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    have hk : Integrable (fun k => Z (recordOf c P r (k,u))) (completedReferenceLaw c P) :=
      P1298.bdd_integrable _ (measurable_of_countable _) C fun k => hC _
    rw [completedReferenceLaw] at hk ⊢
    rw [Measure.integral_compProd hk]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only
    rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
  rw [key X hX hXC, key Y hY hYC]
  simp only [h]

theorem finite_mean (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) {P : ℝ} (hP : 1 < P)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) (m : ℕ)
    (g : ScalarTest c) (h : WordTests c) :
    ∫ e, pathTest c m g h (splitRecord c e) ∂completedRecordLaw c P r =
      ∫ s, scalarMean c m P g h s ∂P1297.scalarRecordLaw c P r := by
  have hT := P1298.peelingTime_pos hP
  have hP0 : 0 < P := by linarith
  have hsm := (P1297.scalarRecord_continuous c).measurable
  unfold P1297.scalarRecordLaw
  rw [integral_map hsm.aemeasurable (scalarMean_measurable c m P g h).aestronglyMeasurable]
  refine record_compare hB c P r hr _ _
    ((pathTest_continuous c m g h).comp (splitRecord_continuous c)).measurable
    ((scalarMean_measurable c m P g h).comp hsm) (testBound c g h)
    (fun e => pathTest_le c m g h _) (fun e => scalarMean_le c m P g h _) fun a u => ?_
  have key := nuisance_mean c hP a m h
    (fun n => g (P1297.scalarRecord c (recordOf c P r ((a,n),u)))) ‖g‖
    (fun n => g.norm_coe_le_norm _)
    (fun n n' hn => by simp only [scalar_congr c P r a u n n' hn])
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun n => ?_)) (key.trans
    (integral_congr_ae (ae_of_all _ fun n => ?_)))
  · simp only [pathTest, wordTest, splitRecord]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : c.sweepRetained i.val
    · simp only [hi, ite_true]
    · simp only [hi, ite_false]
      rw [duration_record c P r _ i hi, freePaths_record c P r _ i hi]; rfl
  · simp only [scalarMean, wordTestMean]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : c.sweepRetained i.val
    · simp only [hi, ite_true]
    · simp only [hi, ite_false]
      rw [duration_record c P r _ i hi, endpoints_record, nearest_scaled hP0]
      have : S12.stepCount P (((n.2.2 i).length : ℝ) / F05.peelingTime P) = (n.2.2 i).length := by
        unfold S12.stepCount
        rw [mul_div_cancel₀ _ hT.ne', Nat.floor_natCast]
      rw [this]; rfl

/-- **The limit of every damped reading is fixed by the scalar limit law.** -/
theorem test_limit (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) {P : ℕ → ℝ}
    (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop)
    (r : ℕ → (b : Fin c.blocks) → LocalReading c b) (hr : ∀ j b, Measurable (r j b))
    (S : Measure (P1297.ScalarRecord c)) (hSp : IsProbabilityMeasure S)
    (hS : S03.WeakLimit (fun j => P1297.scalarRecordLaw c (P j) (r j)) S) (m : ℕ)
    (g : ScalarTest c) (h : WordTests c) :
    Tendsto (fun j => ∫ e, pathTest c m g h (splitRecord c e) ∂completedRecordLaw c (P j) (r j))
      atTop (𝓝 (∫ s, limitMean c m g h s ∂S)) := by
  let _ : PseudoMetricSpace (P1297.ScalarRecord c) := pseudoMetrizableSpacePseudoMetric _
  have := fun j => P1297.scalarRecordLaw_probability hB c (P j) (r j) (hr j)
  simp only [finite_mean hB c (hP1 _) (r _) (hr _)]
  exact P163.weak_bounded_varying hS (fun j => scalarMean_measurable c m (P j) g h)
    (limitMean_measurable c m g h) (testBound c g h) (fun j s => scalarMean_le c m (P j) g h s)
    (ae_of_all _ fun s y hy => scalarMean_tendsto c m g h hP1 hP hy)

end CriticalFK.P1333
