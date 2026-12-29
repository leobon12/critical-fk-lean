import CriticalFK.P1298Map
import CriticalFK.F08Operations
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Conditional independence passes to a weak limit when, after localization by cutoffs,
the conditional laws of the shared data given the blocks are asymptotically continuous. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal BoundedContinuousFunction
namespace CriticalFK.P1298

variable {E M X U : Type} [MeasurableSpace E] [MeasurableSpace M] [MeasurableSpace X]
  [MeasurableSpace U]

theorem bdd_integrable (R : Measure E) [IsFiniteMeasure R] {g : E → ℝ} (hg : Measurable g)
    (C : ℝ) (hC : ∀ e, |g e| ≤ C) : Integrable g R :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)

/-- An approximate identity for bounded continuous tests extends to bounded Borel tests. -/
theorem extend_tests {Z : Type} [TopologicalSpace Z] [PseudoMetrizableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (R : Measure E) [IsProbabilityMeasure R] (z : E → Z) (hz : Measurable z)
    (w : E → ℝ) (hw : Measurable w) (C : ℝ) (hC : ∀ e, |w e| ≤ C) (δ : ℝ)
    (h : ∀ g : Z →ᵇ ℝ, |∫ e, w e * g (z e) ∂R| ≤ ‖g‖ * δ)
    (hδ : 0 ≤ δ) (g : Z → ℝ) (hg : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) :
    |∫ e, w e * g (z e) ∂R| ≤ δ := by
  have hC0 : 0 ≤ C := by
    obtain ⟨t⟩ := nonempty_of_isProbabilityMeasure R
    exact (abs_nonneg _).trans (hC t)
  have : IsProbabilityMeasure (R.map z) :=
    (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).2 inferInstance
  have hgi : Integrable g (R.map z) := bdd_integrable _ hg 1 hg1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk, -⟩ := hgi.exists_boundedContinuous_integral_sub_le
    (show 0 < ε / (C+1) by positivity)
  let k' : Z →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => max (-1) (min 1 (k x))) (by fun_prop) 1 (by
      intro x; rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
  have hk1 : ‖k'‖ ≤ 1 := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _
  have hclip : ∀ x, |g x - k' x| ≤ ‖g x - k x‖ := by
    intro x
    have hx := abs_le.1 (hg1 x)
    change |g x - max (-1) (min 1 (k x))| ≤ _
    have he : g x = max (-1) (min 1 (g x)) := by rw [min_eq_right hx.2, max_eq_right hx.1]
    conv_lhs => rw [he]
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    rfl
  have hk'm : Measurable k' := k'.continuous.measurable
  have hkm : Measurable k := k.continuous.measurable
  have e1 : ∫ e, |g (z e) - k' (z e)| ∂R ≤ ε / (C+1) := by
    refine le_trans ?_ hk
    rw [integral_map (f := fun x => ‖g x - k x‖) hz.aemeasurable
      (hg.sub hkm).norm.aestronglyMeasurable]
    refine integral_mono (bdd_integrable _ ((hg.comp hz).sub (hk'm.comp hz)).norm 2 ?_)
      (bdd_integrable _ ((hg.comp hz).sub (hkm.comp hz)).norm (1+‖k‖) ?_) fun e => hclip _
    · intro e
      have h1 := hg1 (z e)
      have h2 := (k'.norm_coe_le_norm (z e)).trans hk1
      rw [abs_abs]
      exact (norm_sub_le (g (z e)) (k' (z e))).trans (by rw [Real.norm_eq_abs]; linarith)
    · intro e
      rw [abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add (hg1 _) (k.norm_coe_le_norm _))
  have i1 : Integrable (fun e => w e * g (z e)) R :=
    bdd_integrable _ (hw.mul (hg.comp hz)) (C*1) fun e => by
      rw [abs_mul]; exact mul_le_mul (hC e) (hg1 _) (abs_nonneg _) hC0
  have i2 : Integrable (fun e => w e * k' (z e)) R :=
    bdd_integrable _ (hw.mul (hk'm.comp hz)) (C*1) fun e => by
      rw [abs_mul]
      exact mul_le_mul (hC e) ((k'.norm_coe_le_norm _).trans hk1) (abs_nonneg _) hC0
  have i3 : Integrable (fun e => |g (z e) - k' (z e)|) R :=
    bdd_integrable _ ((hg.comp hz).sub (hk'm.comp hz)).norm 2 fun e => by
      have h1 := hg1 (z e)
      have h2 := (k'.norm_coe_le_norm (z e)).trans hk1
      rw [abs_of_nonneg (abs_nonneg _)]
      exact (norm_sub_le (g (z e)) (k' (z e))).trans (by rw [Real.norm_eq_abs]; linarith)
  have e2 : |(∫ e, w e * g (z e) ∂R) - ∫ e, w e * k' (z e) ∂R| ≤ C * (ε / (C+1)) := by
    rw [← integral_sub i1 i2]
    refine abs_integral_le_integral_abs.trans (le_trans ?_ (mul_le_mul_of_nonneg_left e1 hC0))
    rw [← integral_const_mul]
    refine integral_mono (i1.sub i2).abs (i3.const_mul _) fun e => ?_
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC e) (abs_nonneg _)
  have e3 : C * (ε / (C+1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have e4 := (h k').trans (mul_le_of_le_one_left hδ hk1)
  have := abs_sub_abs_le_abs_sub (∫ e, w e * g (z e) ∂R) (∫ e, w e * k' (z e) ∂R)
  linarith

/-- **Kernel identification.** s shared data, x parameters, u payloads. -/
theorem kernel_of_localized [TopologicalSpace M] [PseudoMetrizableSpace M] [BorelSpace M]
    [TopologicalSpace (X × U)] [PseudoMetrizableSpace (X × U)] [BorelSpace (X × U)]
    (R : Measure E) [IsProbabilityMeasure R] (s : E → M) (x : E → X) (u : E → U)
    (hs : Measurable s) (hx : Measurable x) (hu : Measurable u)
    (κ : Kernel X U) [IsMarkovKernel κ]
    (hκ : R.map (fun e => (x e, u e)) = (R.map x) ⊗ₘ κ)
    (ψ : ℕ → M → ℝ) (hψ : ∀ m, Measurable (ψ m)) (hψ1 : ∀ m a, ψ m a ∈ Icc (0:ℝ) 1)
    (hlim : ∀ᵐ e ∂R, Tendsto (fun m => ψ m (s e)) atTop (𝓝 1))
    (h : ∀ m (f : M →ᵇ ℝ), ∃ r : X → ℝ, Measurable r ∧ (∀ a, |r a| ≤ ‖f‖) ∧
      ∀ g : (X × U) →ᵇ ℝ,
        |∫ e, (f (s e) * ψ m (s e) - r (x e)) * g (x e, u e) ∂R| ≤
          ‖g‖ * (‖f‖ * ∫ e, (1 - ψ m (s e)) ∂R)) :
    R.map (fun e => ((s e, x e), u e)) =
      (R.map fun e => (s e, x e)) ⊗ₘ κ.comap Prod.snd measurable_snd := by
  have hxu := hx.prodMk hu
  have hsx := hs.prodMk hx
  -- the localized tails vanish
  have htail : Tendsto (fun m => ∫ e, (1 - ψ m (s e)) ∂R) atTop (𝓝 0) := by
    have h0 : (0:ℝ) = ∫ e, (0:ℝ) ∂R := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun m => (measurable_const.sub ((hψ m).comp hs)).aestronglyMeasurable)
      (integrable_const _) (fun m => ae_of_all _ fun e => ?_) ?_
    · have := hψ1 m (s e)
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]
    · filter_upwards [hlim] with e he
      simpa using he.const_sub 1
  have key : ∀ (B : Set X) (C : Set U), MeasurableSet B → MeasurableSet C → ∀ f : M →ᵇ ℝ,
      ∫ e, f (s e) * (B.indicator 1 (x e) * C.indicator 1 (u e)) ∂R =
      ∫ e, f (s e) * (B.indicator 1 (x e) * (κ (x e)).real C) ∂R := by
    intro B C hB hC f
    let g1 : X × U → ℝ := fun z => B.indicator 1 z.1 * C.indicator 1 z.2
    let g2 : X × U → ℝ := fun z => B.indicator 1 z.1 * (κ z.1).real C
    have m1 : Measurable g1 := ((measurable_one.indicator hB).comp measurable_fst).mul
      ((measurable_one.indicator hC).comp measurable_snd)
    have m2 : Measurable g2 := ((measurable_one.indicator hB).comp measurable_fst).mul
      ((κ.measurable_coe hC).ennreal_toReal.comp measurable_fst)
    have hB1 : ∀ a, |B.indicator (1 : X → ℝ) a| ≤ 1 := fun a => by
      by_cases ha : a ∈ B <;> simp [ha]
    have hC1 : ∀ a, |C.indicator (1 : U → ℝ) a| ≤ 1 := fun a => by
      by_cases ha : a ∈ C <;> simp [ha]
    have b1 : ∀ z, |g1 z| ≤ 1 := fun z => by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hC1 _)).trans (hB1 _)
    have b2 : ∀ z, |g2 z| ≤ 1 := fun z => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)).trans (hB1 _)
    -- a weight which reads x does not see the difference
    have hr0 : ∀ r : X → ℝ, Measurable r → ∀ c : ℝ, (∀ a, |r a| ≤ c) →
        ∫ e, r (x e) * g1 (x e, u e) ∂R = ∫ e, r (x e) * g2 (x e, u e) ∂R := by
      intro r hr c hc
      have mm : ∀ g : X × U → ℝ, Measurable g → Measurable (fun z : X × U => r z.1 * g z) :=
        fun g hg => (hr.comp measurable_fst).mul hg
      have ii : ∀ g : X × U → ℝ, Measurable g → (∀ z, |g z| ≤ 1) →
          Integrable (fun z : X × U => r z.1 * g z) ((R.map x) ⊗ₘ κ) := fun g hg hb => by
        have : IsProbabilityMeasure (R.map x) :=
          (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).2 inferInstance
        refine bdd_integrable _ (mm g hg) c fun z => ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hb z)).trans (hc _)
      have hmap : ∀ g : X × U → ℝ, Measurable g → ∫ e, r (x e) * g (x e, u e) ∂R =
          ∫ z, r z.1 * g z ∂((R.map x) ⊗ₘ κ) := fun g hg => by
        rw [← hκ, integral_map hxu.aemeasurable (mm g hg).aestronglyMeasurable]
      rw [hmap g1 m1, hmap g2 m2, Measure.integral_compProd (ii g1 m1 b1),
        Measure.integral_compProd (ii g2 m2 b2)]
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      simp only [g1, g2, integral_const_mul, integral_const, probReal_univ, one_smul]
      rw [integral_indicator_one hC]
    let W : ℕ → ℝ := fun m => ∫ e, f (s e) * ψ m (s e) * (g1 (x e, u e) - g2 (x e, u e)) ∂R
    have hW0 : Tendsto W atTop (𝓝 0) := by
      have hb : ∀ m, |W m| ≤ 2 * (‖f‖ * ∫ e, (1 - ψ m (s e)) ∂R) := by
        intro m
        obtain ⟨r, hrm, hrb, hr⟩ := h m f
        have hwm : Measurable fun e => f (s e) * ψ m (s e) - r (x e) :=
          ((f.continuous.measurable.comp hs).mul ((hψ m).comp hs)).sub (hrm.comp hx)
        have hwb : ∀ e, |f (s e) * ψ m (s e) - r (x e)| ≤ ‖f‖ + ‖f‖ := fun e => by
          refine (abs_sub _ _).trans (add_le_add ?_ (hrb _))
          rw [abs_mul]
          have := hψ1 m (s e)
          rw [abs_of_nonneg this.1]
          exact (mul_le_of_le_one_right (abs_nonneg _) this.2).trans (f.norm_coe_le_norm _)
        have hδ : 0 ≤ ‖f‖ * ∫ e, (1 - ψ m (s e)) ∂R :=
          mul_nonneg (norm_nonneg _) (integral_nonneg fun e => by
            have := (hψ1 m (s e)).2; simp only [Pi.zero_apply]; linarith)
        have t1 := extend_tests R (fun e => (x e, u e)) hxu _ hwm _ hwb _ hr hδ g1 m1 b1
        have t2 := extend_tests R (fun e => (x e, u e)) hxu _ hwm _ hwb _ hr hδ g2 m2 b2
        have ig : ∀ g : X × U → ℝ, Measurable g → (∀ z, |g z| ≤ 1) → ∀ v : E → ℝ, Measurable v →
            ∀ c : ℝ, (∀ e, |v e| ≤ c) → Integrable (fun e => v e * g (x e, u e)) R :=
          fun g hg hb v hv c hc => bdd_integrable _ (hv.mul (hg.comp hxu)) c fun e => by
            rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (hc e)
        have hrx : Measurable fun e => r (x e) := hrm.comp hx
        have e1 := hr0 r hrm _ hrb
        have e2 : W m = (∫ e, (f (s e) * ψ m (s e) - r (x e)) * g1 (x e, u e) ∂R) -
            ∫ e, (f (s e) * ψ m (s e) - r (x e)) * g2 (x e, u e) ∂R := by
          have i1 := ig g1 m1 b1 _ hwm _ hwb
          have i2 := ig g2 m2 b2 _ hwm _ hwb
          have i3 := ig g1 m1 b1 _ hrx _ (fun e => hrb (x e))
          have i4 := ig g2 m2 b2 _ hrx _ (fun e => hrb (x e))
          have e3 : W m = ((∫ e, (f (s e) * ψ m (s e) - r (x e)) * g1 (x e, u e) ∂R) +
              ∫ e, r (x e) * g1 (x e, u e) ∂R) -
              ((∫ e, (f (s e) * ψ m (s e) - r (x e)) * g2 (x e, u e) ∂R) +
              ∫ e, r (x e) * g2 (x e, u e) ∂R) := by
            rw [← integral_add i1 i3, ← integral_add i2 i4]
            refine Eq.trans ?_ (integral_sub (i1.add i3) (i2.add i4))
            refine integral_congr_ae (ae_of_all _ fun e => ?_)
            ring
          rw [e3, e1]; ring
        rw [e2]
        exact (abs_sub _ _).trans (by linarith)
      refine squeeze_zero_norm hb ?_
      simpa using (htail.const_mul ‖f‖).const_mul 2
    have hW1 : Tendsto W atTop (𝓝 (∫ e, f (s e) * (g1 (x e, u e) - g2 (x e, u e)) ∂R)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖ * 2)
        (fun m => (((f.continuous.measurable.comp hs).mul ((hψ m).comp hs)).mul
          ((m1.comp hxu).sub (m2.comp hxu))).aestronglyMeasurable)
        (integrable_const _) (fun m => ae_of_all _ fun e => ?_) ?_
      · rw [norm_mul, norm_mul]
        have := hψ1 m (s e)
        refine mul_le_mul ?_ ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (norm_nonneg _)
        · rw [Real.norm_of_nonneg this.1]
          exact (mul_le_of_le_one_right (norm_nonneg _) this.2).trans (f.norm_coe_le_norm _)
        · have := b1 (x e, u e); have := b2 (x e, u e)
          simp only [Real.norm_eq_abs]; linarith
      · filter_upwards [hlim] with e he
        simpa using (he.const_mul (f (s e))).mul_const (g1 (x e, u e) - g2 (x e, u e))
    have h0 := tendsto_nhds_unique hW0 hW1
    have j1 : ∀ g : X × U → ℝ, Measurable g → (∀ z, |g z| ≤ 1) →
        Integrable (fun e => f (s e) * g (x e, u e)) R := fun g hg hb =>
      bdd_integrable _ ((f.continuous.measurable.comp hs).mul (hg.comp hxu)) ‖f‖ fun e => by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (f.norm_coe_le_norm _)
    have h2 : (∫ e, f (s e) * (g1 (x e, u e) - g2 (x e, u e)) ∂R) =
        (∫ e, f (s e) * g1 (x e, u e) ∂R) - ∫ e, f (s e) * g2 (x e, u e) ∂R := by
      rw [← integral_sub (j1 g1 m1 b1) (j1 g2 m2 b2)]
      exact integral_congr_ae (ae_of_all _ fun e => by simp only; ring)
    exact sub_eq_zero.1 (h2 ▸ h0.symm)
  -- from bounded continuous tests of s to Borel rectangles
  have hprob : IsProbabilityMeasure (R.map fun e => (s e, x e)) :=
    (Measure.isProbabilityMeasure_map_iff hsx.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (R.map fun e => ((s e, x e), u e)) :=
    (Measure.isProbabilityMeasure_map_iff (hsx.prodMk hu).aemeasurable).2 inferInstance
  refine Measure.ext_prod₃' ?_
  intro A B C hA hB hC
  let d : E → ℝ≥0∞ := fun e => B.indicator (fun a => κ a C) (x e)
  have hd : Measurable d := ((κ.measurable_coe hC).indicator hB).comp hx
  have hd1 : ∀ e, d e ≤ 1 := fun e => by
    by_cases he : x e ∈ B
    · simp only [d, indicator_of_mem he]; exact prob_le_one
    · simp [d, he]
  have hS : MeasurableSet (x ⁻¹' B ∩ u ⁻¹' C) := (hx hB).inter (hu hC)
  have : IsFiniteMeasure (R.withDensity d) := isFiniteMeasure_withDensity
    (ne_top_of_le_ne_top (by simp) (lintegral_mono (μ := R) hd1))
  have hν : (R.restrict (x ⁻¹' B ∩ u ⁻¹' C)).map s = (R.withDensity d).map s := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map hs.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_map hs.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hd
        (ae_of_all _ fun e => (hd1 e).trans_lt ENNReal.one_lt_top), ← integral_indicator hS]
    refine (integral_congr_ae (ae_of_all _ fun e => ?_)).trans ((key B C hB hC f).trans
      (integral_congr_ae (ae_of_all _ fun e => ?_)))
    · by_cases h1 : x e ∈ B <;> by_cases h2 : u e ∈ C <;> simp [indicator, h1, h2]
    · by_cases h1 : x e ∈ B <;> simp [d, h1, Measure.real, mul_comm]
  have hA' := congrArg (fun ν : Measure M => ν A) hν
  rw [Measure.map_apply hs hA, Measure.map_apply hs hA, Measure.restrict_apply (hs hA),
    withDensity_apply _ (hs hA)] at hA'
  rw [Measure.map_apply (hsx.prodMk hu) ((hA.prod hB).prod hC),
    Measure.compProd_apply_prod (hA.prod hB) hC,
    setLIntegral_map (hA.prod hB) ((κ.comap Prod.snd measurable_snd).measurable_coe hC) hsx]
  have e1 : (fun e => ((s e, x e), u e)) ⁻¹' ((A ×ˢ B) ×ˢ C) =
      s ⁻¹' A ∩ (x ⁻¹' B ∩ u ⁻¹' C) := by
    ext e; simp [and_assoc]
  have e2 : (fun e => (s e, x e)) ⁻¹' (A ×ˢ B) = s ⁻¹' A ∩ x ⁻¹' B := rfl
  rw [e1, hA', e2, ← lintegral_indicator (hs hA),
    ← lintegral_indicator ((hs hA).inter (hx hB))]
  refine lintegral_congr fun e => ?_
  by_cases h1 : s e ∈ A <;> by_cases h2 : x e ∈ B <;> simp [indicator, h1, h2, d]

end CriticalFK.P1298
