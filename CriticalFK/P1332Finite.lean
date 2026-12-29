import CriticalFK.P1332Outline

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1332
open I01 P1297 P1298

/-- Conditional means with the entire block observation fixed. -/
def recordMean (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (g : ChartRecord c → ℝ)
    (t : BlockAtoms c × (Fin c.blocks → BlockSeeds)) : ℝ :=
  ∫ n, g (recordOf c P r ((t.1,n),t.2)) ∂nuisanceLaw c P t.1

theorem recordMean_measurable (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b))
    (g : ChartRecord c → ℝ) (hg : Measurable g) : Measurable (recordMean c P r g) := by
  apply measurable_from_prod_countable_right
  intro a
  have := P562.nuisanceLaw_probability c P a
  have hm : Measurable fun z : (Fin c.blocks → BlockSeeds) × NuisanceStage c =>
      g (recordOf c P r ((a,z.2),z.1)) :=
    hg.comp ((P562.recordOf_measurable hB c P r hr).comp
      ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := nuisanceLaw c P a)).measurable

theorem recordMean_le (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (g : ChartRecord c → ℝ)
    (C : ℝ) (hC : ∀ e, |g e| ≤ C) (t : BlockAtoms c × (Fin c.blocks → BlockSeeds)) :
    |recordMean c P r g t| ≤ C := by
  have := P562.nuisanceLaw_probability c P t.1
  have h := norm_integral_le_of_norm_le_const (μ := nuisanceLaw c P t.1)
    (f := fun n => g (recordOf c P r ((t.1,n),t.2))) (C := C)
    (ae_of_all _ fun n => hC _)
  simpa only [recordMean, probReal_univ, mul_one, Real.norm_eq_abs] using h

/-- Fubini for arbitrary joint readings, including all the Borel reader payloads. -/
theorem record_integral_full (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b))
    (g : ChartRecord c → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ e, |g e| ≤ C) :
    ∫ e, g e ∂completedRecordLaw c P r =
      ∫ t, recordMean c P r g t ∂blockTapeLaw c P := by
  have := fun b => blockLaw_probability c b P
  have := P562.blockSeedsLaw_probability
  have := P562.nuisanceKernel_markov c P
  have := completedReference_probability c P
  have hm := P562.recordOf_measurable hB c P r hr
  have hi : Integrable (fun z => g (recordOf c P r z)) ((completedReferenceLaw c P).prod
    (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw)) :=
    bdd_integrable _ (hg.comp hm) C fun z => hC _
  rw [completedRecordLaw, integral_map hm.aemeasurable hg.aestronglyMeasurable,
    integral_prod_symm _ hi]
  have hi' := bdd_integrable (blockTapeLaw c P) (recordMean_measurable hB c P r hr g hg)
    C (recordMean_le c P r g C hC)
  rw [blockTapeLaw] at hi' ⊢
  rw [integral_prod_symm _ hi']
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have hk : Measurable fun k : RawChartKey c => g (recordOf c P r (k,w)) :=
    measurable_of_countable _
  dsimp only
  rw [completedReferenceLaw]
  rw [Measure.integral_compProd (bdd_integrable _ hk C fun k => hC _)]
  exact integral_congr_ae (ae_of_all _ fun a => by
    dsimp only
    rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
    rfl)

/-- Removing a conditional cutoff costs twice its missing mass. Zero denominators
are included: the quotient is zero and the missing mass is then one. -/
theorem normalized_cutoff_error {E : Type} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (f ψ : E → ℝ)
    (hf : Measurable f) (hψ : Measurable ψ) (C : ℝ) (hC : 0 ≤ C)
    (hfb : ∀ x, |f x| ≤ C) (hψb : ∀ x, ψ x ∈ Icc (0:ℝ) 1) :
    |(∫ x, f x ∂μ) - (∫ x, f x * ψ x ∂μ) / (∫ x, ψ x ∂μ)| ≤
      2 * C * (1 - ∫ x, ψ x ∂μ) := by
  have hψabs : ∀ x, |ψ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hψb x).1]; exact (hψb x).2
  have hi := bdd_integrable μ hf C hfb
  have hpi := bdd_integrable μ hψ 1 hψabs
  have hb : ∀ x, |f x * ψ x| ≤ C := fun x => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hψabs x)).trans (hfb x)
  have hbi : Integrable (fun x => f x * ψ x) μ := bdd_integrable μ (hf.mul hψ) C hb
  set w := ∫ x, ψ x ∂μ
  set B := ∫ x, f x * ψ x ∂μ
  have hw0 : 0 ≤ w := integral_nonneg fun x => (hψb x).1
  have hw1 : w ≤ 1 := by
    calc _ ≤ ∫ _x, (1:ℝ) ∂μ := integral_mono hpi (integrable_const _) fun x => (hψb x).2
         _ = 1 := by simp
  have hBw : |B| ≤ C * w := by
    rw [show C * w = ∫ x, C * ψ x ∂μ by rw [integral_const_mul]]
    apply abs_integral_le_integral_abs.trans
    exact integral_mono hbi.abs (hpi.const_mul C) fun x => by
      rw [abs_mul, abs_of_nonneg (hψb x).1]
      exact mul_le_mul_of_nonneg_right (hfb x) (hψb x).1
  have hq : |B / w| ≤ C := by
    rw [abs_div, abs_of_nonneg hw0]
    exact div_le_of_le_mul₀ hw0 hC hBw
  have heq : B = w * (B / w) := by
    by_cases h0 : w = 0
    · have hB0 : B = 0 := abs_nonpos_iff.1 (by simpa [h0] using hBw)
      simp [h0, hB0]
    · exact (mul_div_cancel₀ _ h0).symm
  have hAB : |(∫ x, f x ∂μ) - B| ≤ C * (1 - w) := by
    change |(∫ x, f x ∂μ) - ∫ x, f x * ψ x ∂μ| ≤ _
    rw [← integral_sub hi hbi]
    have he : C * (1 - w) = ∫ x, C * (1 - ψ x) ∂μ := by
      rw [integral_const_mul, integral_sub (integrable_const _) hpi]
      simp [w]
    rw [he]
    exact abs_integral_le_integral_abs.trans (integral_mono (hi.sub hbi).abs
      (((integrable_const (1:ℝ)).sub hpi).const_mul C) fun x => by
        rw [show f x - f x * ψ x = f x * (1 - ψ x) by ring, abs_mul,
          abs_of_nonneg (sub_nonneg.2 (hψb x).2)]
        exact mul_le_mul_of_nonneg_right (hfb x) (sub_nonneg.2 (hψb x).2))
  have hBQ : |B - B / w| ≤ C * (1 - w) := by
    calc _ = |(w - 1) * (B / w)| := by congr 1; nlinarith [heq]
         _ = (1 - w) * |B / w| := by rw [abs_mul, abs_of_nonpos (by linarith)]; ring
         _ ≤ C * (1 - w) := by nlinarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.2 hw1)]
  have htri := abs_add_le ((∫ x, f x ∂μ) - B) (B - B / w)
  have e : (∫ x, f x ∂μ) - B + (B - B / w) = (∫ x, f x ∂μ) - B / w := by ring
  rw [e] at htri
  linarith

/-- Exact quantitative comparison with the localized scalar mean. -/
theorem scalar_localized_error (hB : I01.BlockReadoutBorel) (c : FiniteChartCode)
    (m : ℕ) (P : ℝ) (r : (b : Fin c.blocks) → LocalReading c b)
    (hr : ∀ b, Measurable (r b)) (f : ScalarRecord c →ᵇ ℝ) :
    |(∫ e, f e ∂scalarRecordLaw c P r) - localizedMean c m P r f| ≤
      2 * ‖f‖ * cutoffError c m P r := by
  let g : ChartRecord c → ℝ := fun e => f (scalarRecord c e)
  let ψ : ChartRecord c → ℝ := fun e => durationCut c m e.1
  have hg : Measurable g := f.continuous.measurable.comp (scalarRecord_continuous c).measurable
  have hψ : Measurable ψ := (durationCut_continuous c m).measurable.comp measurable_fst
  have hgB : ∀ e, |g e| ≤ ‖f‖ := fun e => f.norm_coe_le_norm _
  have hψB : ∀ e, ψ e ∈ Icc (0:ℝ) 1 := fun e => durationCut_mem c m e.1
  have hgpB : ∀ e, |g e * ψ e| ≤ ‖f‖ := fun e => by
    rw [abs_mul, abs_of_nonneg (hψB e).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hψB e).2).trans (hgB e)
  let A := recordMean c P r g
  let B := recordMean c P r (fun e => g e * ψ e)
  let w := fun t : BlockAtoms c × (Fin c.blocks → BlockSeeds) =>
    kernelMean c P t.1 (durationCut c m)
  have hAm : Measurable A := recordMean_measurable hB c P r hr g hg
  have hBm : Measurable B := recordMean_measurable hB c P r hr _ (hg.mul hψ)
  have hwm : Measurable w := (kernelMean_measurable c P _).comp measurable_fst
  have hw : ∀ t, w t ∈ Icc (0:ℝ) 1 := fun t =>
    ⟨integral_nonneg fun n => (durationCut_mem c m _).1,
      (le_abs_self _).trans (kernelMean_le c P t.1 _ 1 fun s => by
        rw [abs_of_nonneg (durationCut_mem c m s).1]; exact (durationCut_mem c m s).2)⟩
  have hBw : ∀ t, |B t| ≤ ‖f‖ * w t := by
    intro t
    have := P562.nuisanceLaw_probability c P t.1
    rw [show ‖f‖ * w t = ∫ n, ‖f‖ * ψ (recordOf c P r ((t.1,n),t.2))
      ∂nuisanceLaw c P t.1 by rw [integral_const_mul]; rfl]
    exact abs_integral_le_integral_abs.trans (integral_mono
      (bdd_integrable _ (measurable_of_countable _) ‖f‖ fun n => by rw [abs_abs]; exact hgpB _)
      (bdd_integrable _ (measurable_of_countable _) ‖f‖ fun n => by
        rw [abs_mul, abs_norm, abs_of_nonneg (hψB _).1]
        exact mul_le_of_le_one_right (norm_nonneg _) (hψB _).2) fun n => by
          rw [abs_mul, abs_of_nonneg (hψB _).1]
          exact mul_le_mul_of_nonneg_right (hgB _) (hψB _).1)
  have hQB : ∀ t, |B t / w t| ≤ ‖f‖ := fun t => by
    rw [abs_div, abs_of_nonneg (hw t).1]
    exact div_le_of_le_mul₀ (hw t).1 (norm_nonneg _) (hBw t)
  have hAB : ∀ t, |A t - B t / w t| ≤ 2 * ‖f‖ * (1 - w t) := by
    intro t
    have := P562.nuisanceLaw_probability c P t.1
    exact normalized_cutoff_error _ _ _ (measurable_of_countable _) (measurable_of_countable _)
      ‖f‖ (norm_nonneg _) (fun n => hgB _) (fun n => hψB _)
  have hE : cutoffError c m P r = ∫ t, (1 - w t) ∂blockTapeLaw c P := by
    unfold cutoffError
    change (∫ e, (1 - ψ e) ∂completedRecordLaw c P r) = _
    rw [record_integral_full hB c P r hr (fun e => 1 - ψ e)
      (measurable_const.sub hψ) 1 (fun e => by
      have h := hψB e; rw [abs_le]; constructor <;> linarith [h.1,h.2])]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have := P562.nuisanceLaw_probability c P t.1
    unfold recordMean
    rw [integral_sub (integrable_const _) (bdd_integrable _ (measurable_of_countable _) 1
      fun n => by rw [abs_of_nonneg (hψB _).1]; exact (hψB _).2)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rfl
  rw [scalarRecordLaw, integral_map (scalarRecord_continuous c).measurable.aemeasurable
    f.continuous.measurable.aestronglyMeasurable,
    record_integral_full hB c P r hr g hg ‖f‖ hgB, hE, ← integral_const_mul]
  change |(∫ t, A t ∂blockTapeLaw c P) - ∫ t, B t / w t ∂blockTapeLaw c P| ≤ _
  have hiA : Integrable A (blockTapeLaw c P) :=
    bdd_integrable _ hAm ‖f‖ (recordMean_le c P r g ‖f‖ hgB)
  have hiQ : Integrable (fun t => B t / w t) (blockTapeLaw c P) :=
    bdd_integrable _ (hBm.div hwm) ‖f‖ hQB
  rw [← integral_sub hiA hiQ]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun t => abs_nonneg _) ?_ (ae_of_all _ hAB))
  exact (bdd_integrable _ (measurable_const.sub hwm) 1 (fun t => by
    have h := hw t; change |1 - w t| ≤ 1
    rw [abs_le]; constructor <;> linarith [h.1,h.2])).const_mul _

end CriticalFK.P1332
