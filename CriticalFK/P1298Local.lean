import CriticalFK.P1298Weak

/-! The localized identity at a reference weak limit, from continuity of the localized
completion kernel in the block parameters. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1298
open I01

theorem localized_limit (hB : I01.BlockReadoutBorel) (c : FiniteChartCode)
    (hratio : RatioLimit c) (hdisc : DiscrepancyVanishes c) (hsupp : BlocksSupported c)
    (P : ℕ → ℝ) (hP : Tendsto P atTop atTop)
    (ρ : ℕ → (b : Fin c.blocks) → LocalReading c b) (hρ : ∀ j b, Measurable (ρ j b))
    (R : Measure (ChartRecord c)) (hRp : IsProbabilityMeasure R)
    (hR : S03.WeakLimit (fun j => completedRecordLaw c (P j) (ρ j)) R)
    (m : ℕ) (f : Macro →ᵇ ℝ) :
    ∃ r : (Fin c.blocks → BlockParameter) → ℝ, Measurable r ∧ (∀ a, |r a| ≤ ‖f‖) ∧
      ∀ g : ((Fin c.blocks → BlockParameter) × (Fin c.blocks → BlockPayload)) →ᵇ ℝ,
        |∫ e, (f e.1 * durationCut c m e.1 - r (recordParams e)) *
          g (recordParams e, recordPayloads e) ∂ R| ≤
            ‖g‖ * (‖f‖ * ∫ e, (1 - durationCut c m e.1) ∂ R) := by
  obtain ⟨r₀, hr₀, hlim⟩ := hratio m f
  let r : (Fin c.blocks → BlockParameter) → ℝ := fun x => max (-‖f‖) (min ‖f‖ (r₀ x))
  have hrc : Continuous r := continuous_const.max (continuous_const.min hr₀)
  have hrb : ∀ x, |r x| ≤ ‖f‖ := fun x => abs_le.2 ⟨le_max_left _ _,
    max_le (by linarith [norm_nonneg f]) (min_le_left _ _)⟩
  refine ⟨r, hrc.measurable, hrb, fun g => ?_⟩
  set ψ := durationCut c m with hψ
  have hψc : Continuous ψ := durationCut_continuous c m
  have hψ1 : ∀ s, ψ s ∈ Icc (0:ℝ) 1 := durationCut_mem c m
  have hfb : ∀ s, |f s| ≤ ‖f‖ := fun s => f.norm_coe_le_norm s
  have hψb : ∀ s, |ψ s| ≤ 1 := fun s => by rw [abs_of_nonneg (hψ1 s).1]; exact (hψ1 s).2
  have hfψb : ∀ s, |f s * ψ s| ≤ ‖f‖ := fun s => by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hψb s)).trans (hfb s)
  let Q : ℕ → BlockAtoms c × (Fin c.blocks → BlockSeeds) → ℝ := fun j t =>
    kernelMean c (P j) t.1 (fun s => f s * ψ s) / kernelMean c (P j) t.1 ψ
  have hK0 : ∀ j a, kernelMean c (P j) a ψ ∈ Icc (0:ℝ) 1 := fun j a =>
    ⟨integral_nonneg fun n => (hψ1 _).1, (le_abs_self _).trans (kernelMean_le c _ a ψ 1 hψb)⟩
  have hKf : ∀ j a, |kernelMean c (P j) a (fun s => f s * ψ s)| ≤ ‖f‖ * kernelMean c (P j) a ψ := by
    intro j a
    have := P562.nuisanceLaw_probability c (P j) a
    unfold kernelMean
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono
      (bdd_integrable _ (measurable_of_countable _) ‖f‖ fun n => by rw [abs_abs]; exact hfψb _)
      (bdd_integrable _ (measurable_of_countable _) (‖f‖*1) fun n => by
        rw [abs_mul, abs_norm]; exact mul_le_mul_of_nonneg_left (hψb _) (norm_nonneg _)) fun n => ?_)
    simp only [abs_mul, abs_of_nonneg (hψ1 _).1]
    exact mul_le_mul_of_nonneg_right (hfb _) (hψ1 _).1
  have hQb : ∀ j t, |Q j t| ≤ ‖f‖ := fun j t => by
    rw [abs_div, abs_of_nonneg (hK0 j t.1).1]
    exact div_le_of_le_mul₀ (hK0 j t.1).1 (norm_nonneg _) (hKf j t.1)
  have hQm : ∀ j, Measurable (Q j) := fun j =>
    ((kernelMean_measurable c (P j) (fun s => f s * ψ s)).comp measurable_fst).div
      ((kernelMean_measurable c (P j) ψ).comp measurable_fst)
  have hXm : ∀ j, Measurable (fun t : BlockAtoms c × (Fin c.blocks → BlockSeeds) =>
      paramsOf c (P j) t.1) := fun j => (blocksOf_measurable hB c (P j) (ρ j) (hρ j)).fst
  have hw : S03.WeakLimit (fun j => (blockTapeLaw c (P j)).map
      (fun t => paramsOf c (P j) t.1)) (R.map recordParams) := by
    have h := weak_map hR recordParams (recordParams_continuous c)
      (recordParams_continuous c).measurable
    simpa only [record_params hB c _ _ (hρ _)] using h
  have : IsProbabilityMeasure (R.map (recordParams (c := c))) :=
    (Measure.isProbabilityMeasure_map_iff (recordParams_continuous c).measurable.aemeasurable).2
      hRp
  have hprob := fun ε hε => mapping_in_probability (fun j => blockTapeLaw c (P j))
    (R.map recordParams) (fun j => {t | 1 < P j ∧ t.1 ∈ supported c})
    (fun j t => discrepancySize c (P j) t.1) (fun j t => paramsOf c (P j) t.1) hXm Q r hrc
    (by
      intro φ t x hφ ht hd hx
      have h1 := hlim (fun k => P (φ k)) (fun k => (t k).1) x (fun k => (ht k).1)
        (hP.comp hφ) (fun k => (ht k).2) hd hx
      have hx' : |r₀ x| ≤ ‖f‖ := le_of_tendsto h1.abs (.of_forall fun k => hQb (φ k) (t k))
      have : r x = r₀ x := by
        change max _ (min _ _) = _
        rw [min_eq_right (abs_le.1 hx').2, max_eq_right (abs_le.1 hx').1]
      rw [this]; exact h1)
    (fun j t => discrepancySize_nonneg c _ _)
    (by
      filter_upwards [hP.eventually_gt_atTop 1] with j hj
      have h : {t : BlockAtoms c × (Fin c.blocks → BlockSeeds) |
          1 < P j ∧ t.1 ∈ supported c}ᶜ = {t | t.1 ∈ (supported c)ᶜ} := by
        ext t; simp [hj]
      rw [h, tape_fst]; exact hsupp _ hj)
    (fun δ hδ => by
      have h := (hdisc δ hδ).comp hP
      refine h.congr fun j => ?_
      exact (tape_fst c (P j) {a | δ ≤ discrepancySize c (P j) a}).symm)
    hw ε hε
  have hsmall := integral_small (fun j => blockTapeLaw c (P j))
    (fun j t => Q j t - r (paramsOf c (P j) t.1))
    (fun j => (hQm j).sub (hrc.measurable.comp (hXm j))) (‖f‖ + ‖f‖)
    (fun j t => (abs_sub _ _).trans (add_le_add (hQb j t) (hrb _))) hprob
  -- the two sides as limits
  let G1 : ChartRecord c →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun e => (f e.1 * ψ e.1 - r (recordParams e)) * g (recordParams e, recordPayloads e))
    (((f.continuous.comp continuous_fst).mul (hψc.comp continuous_fst)).sub
      (hrc.comp (recordParams_continuous c)) |>.mul
        (g.continuous.comp ((recordParams_continuous c).prodMk (recordPayloads_continuous c))))
    ((‖f‖+‖f‖)*‖g‖) (fun e => by
      rw [norm_mul]
      exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hfψb _) (hrb _)))
        (g.norm_coe_le_norm _) (norm_nonneg _) (by positivity))
  let G2 : ChartRecord c →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun e => 1 - ψ e.1) (continuous_const.sub (hψc.comp continuous_fst)) 1 (fun e => by
      have := hψ1 e.1; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])
  have l1 := (hR.2.2 G1).abs
  have l2 := ((hR.2.2 G2).const_mul ‖f‖).add hsmall |>.const_mul ‖g‖
  rw [add_zero] at l2
  refine le_of_tendsto_of_tendsto' l1 l2 fun j => ?_
  have hgm : Measurable g := g.continuous.measurable
  have hprobj := completedRecord_probability' hB c (P j) (ρ j) (hρ j)
  have hpm : Measurable fun e : ChartRecord c => (recordParams e, recordPayloads e) :=
    (recordParams_continuous c).measurable.prodMk (recordPayloads_continuous c).measurable
  have hblk := blocksOf_measurable hB c (P j) (ρ j) (hρ j)
  have e1 : ∫ e, G1 e ∂completedRecordLaw c (P j) (ρ j) =
      ∫ t, (kernelMean c (P j) t.1 (fun s => f s * ψ s) - r (paramsOf c (P j) t.1)) *
        g (blocksOf c (P j) (ρ j) t) ∂blockTapeLaw c (P j) := by
    have a1 := record_integral hB c (P j) (ρ j) (hρ j) (fun s => f s * ψ s)
      (f.continuous.measurable.mul hψc.measurable) ‖f‖ hfψb g hgm ‖g‖ (fun z => g.norm_coe_le_norm z)
    have a2 := record_integral hB c (P j) (ρ j) (hρ j) (fun _ => 1) measurable_const 1 (by simp)
      (fun z => r z.1 * g z) ((hrc.measurable.comp measurable_fst).mul hgm) (‖f‖*‖g‖) (fun z => by
        rw [abs_mul]
        exact mul_le_mul (hrb _) (g.norm_coe_le_norm _) (abs_nonneg _) (norm_nonneg _))
    have hk : ∀ a, kernelMean c (P j) a (fun _ => 1) = 1 := fun a => by
      have := P562.nuisanceLaw_probability c (P j) a
      simp [kernelMean]
    simp only [hk, one_mul] at a2
    have b1 : Integrable (fun e : ChartRecord c => f e.1 * ψ e.1 *
        g (recordParams e, recordPayloads e)) (completedRecordLaw c (P j) (ρ j)) :=
      bdd_integrable _ (((f.continuous.measurable.mul hψc.measurable).comp measurable_fst).mul
        (hgm.comp hpm)) (‖f‖*‖g‖) fun e => by
          rw [abs_mul]
          exact mul_le_mul (hfψb _) (g.norm_coe_le_norm _) (abs_nonneg _) (norm_nonneg _)
    have b2 : Integrable (fun e : ChartRecord c => r (recordParams e) *
        g (recordParams e, recordPayloads e)) (completedRecordLaw c (P j) (ρ j)) :=
      bdd_integrable _ (((hrc.measurable.comp (recordParams_continuous c).measurable)).mul
        (hgm.comp hpm)) (‖f‖*‖g‖) fun e => by
          rw [abs_mul]
          exact mul_le_mul (hrb _) (g.norm_coe_le_norm _) (abs_nonneg _) (norm_nonneg _)
    have b3 : Integrable (fun t => kernelMean c (P j) t.1 (fun s => f s * ψ s) *
        g (blocksOf c (P j) (ρ j) t)) (blockTapeLaw c (P j)) :=
      bdd_integrable _ (((kernelMean_measurable c (P j) (fun s => f s * ψ s)).comp
        measurable_fst).mul (hgm.comp hblk)) (‖f‖*‖g‖) fun t => by
          rw [abs_mul]
          exact mul_le_mul (kernelMean_le c _ _ _ _ hfψb) (g.norm_coe_le_norm _) (abs_nonneg _)
            (norm_nonneg _)
    have b4 : Integrable (fun t => r (paramsOf c (P j) t.1) *
        g (blocksOf c (P j) (ρ j) t)) (blockTapeLaw c (P j)) :=
      bdd_integrable _ ((hrc.measurable.comp (hXm j)).mul
        (hgm.comp hblk)) (‖f‖*‖g‖) fun t => by
          rw [abs_mul]
          exact mul_le_mul (hrb _) (g.norm_coe_le_norm _) (abs_nonneg _) (norm_nonneg _)
    calc _ = (∫ e, f e.1 * ψ e.1 * g (recordParams e, recordPayloads e)
          ∂completedRecordLaw c (P j) (ρ j)) - ∫ e, r (recordParams e) *
            g (recordParams e, recordPayloads e) ∂completedRecordLaw c (P j) (ρ j) := by
          rw [← integral_sub b1 b2]
          exact integral_congr_ae (ae_of_all _ fun e => sub_mul _ _ _)
      _ = _ := by
          rw [a1, a2]
          refine (integral_sub b3 b4).symm.trans ?_
          exact integral_congr_ae (ae_of_all _ fun t => (sub_mul _ _ _).symm)
  have e2 : ∫ e, G2 e ∂completedRecordLaw c (P j) (ρ j) =
      ∫ t, (1 - kernelMean c (P j) t.1 ψ) ∂blockTapeLaw c (P j) := by
    have a1 := record_integral hB c (P j) (ρ j) (hρ j) (fun s => 1 - ψ s)
      (measurable_const.sub hψc.measurable) 1 (fun s => G2.norm_coe_le_norm ((s, fun _ => 
        ((fun _ => 0, fun _ => stepWordPath 0 []), Classical.arbitrary _))) |>.trans
          (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _))
      (fun _ => 1) measurable_const 1 (by simp)
    simp only [mul_one] at a1
    refine a1.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
    have := P562.nuisanceLaw_probability c (P j) t.1
    unfold kernelMean
    simp only
    rw [integral_sub (integrable_const _) (bdd_integrable _ (measurable_of_countable _) 1
      fun n => hψb _)]
    simp
  rw [e1, e2, ← integral_const_mul]
  have hKm : Measurable fun t : BlockAtoms c × (Fin c.blocks → BlockSeeds) =>
      kernelMean c (P j) t.1 ψ := (kernelMean_measurable c (P j) ψ).comp measurable_fst
  have i1 : Integrable (fun t : BlockAtoms c × (Fin c.blocks → BlockSeeds) =>
      ‖f‖ * (1 - kernelMean c (P j) t.1 ψ)) (blockTapeLaw c (P j)) :=
    (bdd_integrable _ (measurable_const.sub hKm) 1 fun t => by
      have := hK0 j t.1
      change |1 - kernelMean c (P j) t.1 ψ| ≤ 1
      rw [abs_le]; constructor <;> linarith [this.1, this.2]).const_mul _
  have i2 : Integrable (fun t => |Q j t - r (paramsOf c (P j) t.1)|) (blockTapeLaw c (P j)) :=
    (bdd_integrable _ ((hQm j).sub (hrc.measurable.comp (hXm j))) (‖f‖+‖f‖)
      fun t => (abs_sub _ _).trans (add_le_add (hQb j t) (hrb _))).abs
  rw [← integral_add i1 i2, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun t => abs_nonneg _) ((i1.add i2).const_mul _) (ae_of_all _ fun t => ?_))
  simp only [abs_mul]
  rw [mul_comm ‖g‖]
  refine mul_le_mul ?_ (g.norm_coe_le_norm _) (abs_nonneg _) (add_nonneg
    (mul_nonneg (norm_nonneg _) (by linarith [(hK0 j t.1).2])) (abs_nonneg _))
  have hq : kernelMean c (P j) t.1 (fun s => f s * ψ s) = kernelMean c (P j) t.1 ψ * Q j t := by
    by_cases h0 : kernelMean c (P j) t.1 ψ = 0
    · have := hKf j t.1
      rw [h0, mul_zero] at this
      rw [abs_nonpos_iff.1 this, h0, zero_mul]
    · exact (mul_div_cancel₀ _ h0).symm
  rw [hq]
  have h2 : kernelMean c (P j) t.1 ψ * Q j t - r (paramsOf c (P j) t.1) =
      -((1 - kernelMean c (P j) t.1 ψ) * Q j t) + (Q j t - r (paramsOf c (P j) t.1)) := by ring
  rw [h2]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_neg, abs_mul, abs_of_nonneg (by linarith [(hK0 j t.1).2]), mul_comm]
  exact mul_le_mul_of_nonneg_right (hQb j t) (by linarith [(hK0 j t.1).2])

end CriticalFK.P1298
