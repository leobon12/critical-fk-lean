import CriticalFK.S03DefsUnits
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! P594: a limit in law on every event of a sigma algebra may be multiplied by bounded
quantities which converge almost everywhere to a function of this sigma algebra. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P594

section
variable {Z J M : Type*} [MeasurableSpace Z] [TopologicalSpace J] [MeasurableSpace J]
  [OpensMeasurableSpace J] [MeasurableSpace M] {ν : Measure Z} {E : ℕ → Set Z} {E' : Set Z}

theorem mass_diff (hE : ∀ j, NullMeasurableSet (E j) ν) (hE' : NullMeasurableSet E' ν)
    (hin : ∀ᵐ z ∂ν, z ∈ E' → ∀ᶠ j in atTop, z ∈ E j) (hf' : ν E' ≠ ⊤)
    (hm : Tendsto (fun j => ν (E j)) atTop (𝓝 (ν E'))) :
    Tendsto (fun j => ν (E j \ E')) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => ν (E j ∩ E')) atTop (𝓝 (ν E')) := by
    have : IsFiniteMeasure (ν.restrict E') := ⟨by simpa using hf'.lt_top⟩
    have h := tendsto_lintegral_of_dominated_convergence' (μ := ν.restrict E')
      (F := fun j z => (E j).indicator (fun _ => (1 : ℝ≥0∞)) z) (f := fun _ => 1) (fun _ => 1)
      (fun j => (aemeasurable_const.indicator₀ ((hE j).mono_ac
        Measure.restrict_le_self.absolutelyContinuous)))
      (fun j => .of_forall fun z => indicator_le_self' (fun _ _ => bot_le) z)
      (by simpa using hf')
      (by
        filter_upwards [ae_restrict_of_ae hin, ae_restrict_mem₀ hE'] with z hz hz'
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hz hz'] with j hj
        simp [hj])
    simp only [lintegral_const, Measure.restrict_apply_univ, one_mul] at h
    refine h.congr fun j => ?_
    rw [lintegral_indicator_const₀ ((hE j).mono_ac
      Measure.restrict_le_self.absolutelyContinuous), one_mul, Measure.restrict_apply₀
      ((hE j).mono_ac Measure.restrict_le_self.absolutelyContinuous)]
  have h2 : ∀ j, ν (E j ∩ E') ≠ ⊤ := fun j => ne_top_of_le_ne_top hf' (measure_mono inter_subset_right)
  have h3 : ∀ j, ν (E j \ E') = ν (E j) - ν (E j ∩ E') := fun j => by
    rw [← measure_inter_add_sdiff₀ (E j) hE', ENNReal.add_sub_cancel_left (h2 j)]
  simp only [h3]
  simpa using ENNReal.Tendsto.sub hm h1 (Or.inl hf')

/-- A bounded Borel function is a uniform limit of simple functions. -/
theorem exists_simple {g : M → ℝ} (hg : Measurable g) {K : ℝ} (hgK : ∀ m, |g m| ≤ K)
    {ε : ℝ} (hε : 0 < ε) : ∃ s : SimpleFunc M ℝ, ∀ m, |g m - s m| ≤ ε := by
  have hfl : Measurable fun m => ⌊g m / ε⌋ := (hg.div_const ε).floor
  have hfin : (range fun m => ⌊g m / ε⌋).Finite := by
    refine (Set.finite_Icc ⌊-K / ε⌋ ⌊K / ε⌋).subset ?_
    rintro _ ⟨m, rfl⟩
    have := abs_le.1 (hgK m)
    exact ⟨Int.floor_le_floor (div_le_div_of_nonneg_right this.1 hε.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right this.2 hε.le)⟩
  let s0 : SimpleFunc M ℤ := ⟨fun m => ⌊g m / ε⌋, fun k => hfl (measurableSet_singleton k), hfin⟩
  refine ⟨s0.map (fun k : ℤ => ε * (k : ℝ)), fun m => ?_⟩
  change |g m - ε * ⌊g m / ε⌋| ≤ ε
  have h1 := Int.floor_le (g m / ε)
  have h2 := Int.lt_floor_add_one (g m / ε)
  have h3 : ε * (g m / ε) = g m := by field_simp
  rw [abs_le]
  constructor <;> nlinarith

theorem tendsto_mixed (hE : ∀ j, NullMeasurableSet (E j) ν) (hE' : NullMeasurableSet E' ν)
    (hin : ∀ᵐ z ∂ν, z ∈ E' → ∀ᶠ j in atTop, z ∈ E j)
    {S : ℕ → Z → J} {S' : Z → J} (hS : ∀ j, AEMeasurable (S j) (ν.restrict (E j)))
    (hS' : AEMeasurable S' (ν.restrict E')) {r : Z → M} (hr : AEMeasurable r ν)
    (hst : ∀ A, MeasurableSet A → S03.WeakLimit
      (fun j => ((ν.restrict (E j)).restrict (r ⁻¹' A)).map (S j))
      (((ν.restrict E').restrict (r ⁻¹' A)).map S'))
    (f : BoundedContinuousFunction J ℝ) {H : ℕ → Z → ℝ} {g : M → ℝ} (hg : Measurable g)
    {K : ℝ} (hK : 0 ≤ K) (hH : ∀ j z, |H j z| ≤ K) (hgK : ∀ m, |g m| ≤ K)
    (hHm : ∀ j, AEStronglyMeasurable (H j) (ν.restrict (E j)))
    (hlim : ∀ᵐ z ∂ν.restrict E', Tendsto (fun j => H j z) atTop (𝓝 (g (r z)))) :
    Tendsto (fun j => ∫ z in E j, f (S j z) * H j z ∂ν) atTop
      (𝓝 (∫ z in E', f (S' z) * g (r z) ∂ν)) := by
  have hrj : ∀ j, AEMeasurable r (ν.restrict (E j)) := fun j => hr.restrict
  have hr' : AEMeasurable r (ν.restrict E') := hr.restrict
  have hu := hst univ .univ
  simp only [preimage_univ, Measure.restrict_univ] at hu
  have hfj : ∀ j, ν (E j) ≠ ⊤ := fun j => by
    have h := (hu.1 j).measure_univ_lt_top
    rw [Measure.map_apply_of_aemeasurable (hS j) .univ, preimage_univ,
      Measure.restrict_apply_univ] at h
    exact h.ne
  have hf' : ν E' ≠ ⊤ := by
    have h := hu.2.1.measure_univ_lt_top
    rw [Measure.map_apply_of_aemeasurable hS' .univ, preimage_univ,
      Measure.restrict_apply_univ] at h
    exact h.ne
  have fj : ∀ j, IsFiniteMeasure (ν.restrict (E j)) := fun j => ⟨by simpa using (hfj j).lt_top⟩
  have f' : IsFiniteMeasure (ν.restrict E') := ⟨by simpa using hf'.lt_top⟩
  have hmr : Tendsto (fun j => ν.real (E j)) atTop (𝓝 (ν.real E')) := by
    have h := hu.2.2 (BoundedContinuousFunction.const J 1)
    simp only [BoundedContinuousFunction.const_apply] at h
    rw [integral_map hS' aestronglyMeasurable_const] at h
    simp only [fun j => integral_map (hS j) (aestronglyMeasurable_const (b := (1 : ℝ)))] at h
    simpa using h
  have hm : Tendsto (fun j => ν (E j)) atTop (𝓝 (ν E')) := by
    refine (ENNReal.tendsto_toReal_iff hfj hf').1 ?_
    exact hmr
  have hd := mass_diff hE hE' hin hf' hm
  let C := ‖f‖
  have hC : 0 ≤ C := norm_nonneg f
  have hfC : ∀ u, |f u| ≤ C := fun u => f.norm_coe_le_norm u
  have hfm : ∀ j, AEStronglyMeasurable (fun z => f (S j z)) (ν.restrict (E j)) := fun j =>
    (f.continuous.measurable.comp_aemeasurable (hS j)).aestronglyMeasurable
  have hfm' : AEStronglyMeasurable (fun z => f (S' z)) (ν.restrict E') :=
    (f.continuous.measurable.comp_aemeasurable hS').aestronglyMeasurable
  have hsimple : ∀ s : SimpleFunc M ℝ, Tendsto (fun j => ∫ z in E j, f (S j z) * s (r z) ∂ν) atTop
      (𝓝 (∫ z in E', f (S' z) * s (r z) ∂ν)) := by
    intro s
    induction s using SimpleFunc.induction with
    | const a hA =>
      rename_i A
      have h := (hst A hA).2.2 f
      have e : ∀ {μ : Measure Z} {U : Z → J} (_ : AEMeasurable U μ) (_ : AEMeasurable r μ),
          ∫ z, f (U z) * (SimpleFunc.piecewise A hA (SimpleFunc.const M a)
            (SimpleFunc.const M 0)) (r z) ∂μ = a * ∫ u, f u ∂((μ.restrict (r ⁻¹' A)).map U) := by
        intro μ U hU hrμ
        rw [integral_map hU.restrict f.continuous.measurable.aestronglyMeasurable,
          ← integral_indicator₀ (hrμ.nullMeasurable hA), ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun z => ?_)
        by_cases hz : r z ∈ A
        · simp [hz, mul_comm]
        · simp [hz]
      rw [e hS' hr']
      simp only [fun j => e (hS j) (hrj j)]
      exact h.const_mul a
    | add hdis h1 h2 =>
      rename_i s t
      have i : ∀ {μ : Measure Z} [IsFiniteMeasure μ] {U : Z → J} (_ : AEMeasurable U μ)
          (_ : AEMeasurable r μ) (t : SimpleFunc M ℝ), Integrable (fun z => f (U z) * t (r z)) μ := by
        intro μ _ U hU hrμ t
        obtain ⟨B, hB⟩ := t.exists_forall_norm_le
        refine Integrable.of_bound (C := C * B)
          ((f.continuous.measurable.comp_aemeasurable hU).mul
            (t.measurable.comp_aemeasurable hrμ)).aestronglyMeasurable (.of_forall fun z => ?_)
        rw [norm_mul]
        exact mul_le_mul (hfC _) (hB _) (norm_nonneg _) hC
      simp only [SimpleFunc.coe_add, Pi.add_apply, mul_add]
      rw [integral_add (i hS' hr' s) (i hS' hr' t)]
      simp only [fun j => integral_add (i (hS j) (hrj j) s) (i (hS j) (hrj j) t)]
      exact h1.add h2
  have hgr : ∀ {μ : Measure Z}, AEMeasurable r μ → AEStronglyMeasurable (fun z => g (r z)) μ :=
    fun h => (hg.comp_aemeasurable h).aestronglyMeasurable
  have hB : Tendsto (fun j => ∫ z in E j, f (S j z) * g (r z) ∂ν) atTop
      (𝓝 (∫ z in E', f (S' z) * g (r z) ∂ν)) := by
    have dist_le : ∀ (s : SimpleFunc M ℝ) (δ : ℝ), 0 ≤ δ → (∀ m, |g m - s m| ≤ δ) →
        ∀ {μ : Measure Z} [IsFiniteMeasure μ] {U : Z → J} (_ : AEMeasurable U μ)
          (_ : AEMeasurable r μ),
          |∫ z, f (U z) * g (r z) ∂μ - ∫ z, f (U z) * s (r z) ∂μ| ≤ C * δ * μ.real univ := by
      intro s δ hδ hs μ _ U hU hrμ
      have hfU := (f.continuous.measurable.comp_aemeasurable hU).aestronglyMeasurable
      obtain ⟨B, hB⟩ := s.exists_forall_norm_le
      have i1 : Integrable (fun z => f (U z) * g (r z)) μ :=
        Integrable.of_bound (C := C * K) (hfU.mul (hgr hrμ)) (.of_forall fun z => by
          rw [norm_mul]; exact mul_le_mul (hfC _) (hgK _) (norm_nonneg _) hC)
      have i2 : Integrable (fun z => f (U z) * s (r z)) μ :=
        Integrable.of_bound (C := C * B) (hfU.mul
          (s.measurable.comp_aemeasurable hrμ).aestronglyMeasurable) (.of_forall fun z => by
          rw [norm_mul]; exact mul_le_mul (hfC _) (hB _) (norm_nonneg _) hC)
      rw [← integral_sub i1 i2, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le_const (.of_forall fun z => ?_)
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (hfC _) (hs _) (norm_nonneg _) hC
    rw [Metric.tendsto_atTop]
    intro ε hε
    let W := ν.real E' + 1
    have hW : 0 < W := by positivity
    obtain ⟨s, hs⟩ := exists_simple hg hgK (ε := ε / (4 * (C + 1) * W)) (by positivity)
    have hmb : ∀ᶠ j in atTop, ν.real (E j) ≤ W :=
      (hmr.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
    have hs2 := (Metric.tendsto_atTop.1 (hsimple s)) (ε / 4) (by positivity)
    obtain ⟨N1, hN1⟩ := hs2
    obtain ⟨N2, hN2⟩ := eventually_atTop.1 hmb
    refine ⟨max N1 N2, fun j hj => ?_⟩
    have a1 := dist_le s _ (by positivity) hs (hS j) (hrj j)
    have a2 := dist_le s _ (by positivity) hs hS' hr'
    have a3 := hN1 j ((le_max_left _ _).trans hj)
    have a4 := hN2 j ((le_max_right _ _).trans hj)
    have key : C * (ε / (4 * (C + 1) * W)) * W ≤ ε / 4 := by
      have : C * (ε / (4 * (C + 1) * W)) * W = (C / (C + 1)) * (ε / 4) := by field_simp
      rw [this]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    have hc0 : 0 ≤ C * (ε / (4 * (C + 1) * W)) := by positivity
    rw [measureReal_restrict_apply_univ] at a1 a2
    have b1 := a1.trans ((mul_le_mul_of_nonneg_left a4 hc0).trans key)
    have b2 := a2.trans ((mul_le_mul_of_nonneg_left (by linarith : ν.real E' ≤ W) hc0).trans key)
    rw [Real.dist_eq] at a3 ⊢
    have c1 := abs_le.1 b1
    have c2 := abs_le.1 b2
    have c3 := abs_lt.1 a3
    rw [abs_lt]
    constructor <;> linarith
  have hz : Tendsto (fun j => ∫ z in E j, |H j z - g (r z)| ∂ν) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => ∫ z in E', (E j).indicator (fun z => |H j z - g (r z)|) z ∂ν)
        atTop (𝓝 0) := by
      have hac : ν.restrict E' ≪ ν := Measure.restrict_le_self.absolutelyContinuous
      have hmj : ∀ j, AEStronglyMeasurable ((E j).indicator fun z => |H j z - g (r z)|) ν := by
        intro j
        rw [aestronglyMeasurable_indicator_iff₀ (hE j)]
        exact ((hHm j).sub (hgr (hrj j))).norm
      have h := tendsto_integral_of_dominated_convergence (μ := ν.restrict E')
        (F := fun j => (E j).indicator (fun z => |H j z - g (r z)|)) (f := fun _ => 0)
        (fun _ => 2 * K) (fun j => (hmj j).mono_ac hac) (integrable_const _)
        (fun j => .of_forall fun z => by
          rw [Real.norm_eq_abs]
          by_cases hj : z ∈ E j
          · rw [indicator_of_mem hj, abs_abs]
            have := abs_le.1 (hH j z); have := abs_le.1 (hgK (r z))
            rw [abs_le]; constructor <;> linarith
          · rw [indicator_of_notMem hj, abs_zero]; linarith)
        (by
          filter_upwards [hlim] with z hzl
          have h0 : Tendsto (fun j => |H j z - g (r z)|) atTop (𝓝 0) := by
            simpa using (hzl.sub_const (g (r z))).abs
          refine squeeze_zero (fun j => indicator_nonneg (fun _ _ => abs_nonneg _) _)
            (fun j => indicator_le_self' (fun _ _ => abs_nonneg _) _) h0)
      simpa using h
    have h2 : Tendsto (fun j => 2 * K * ν.real (E j \ E')) atTop (𝓝 0) := by
      have : Tendsto (fun j => ν.real (E j \ E')) atTop (𝓝 0) := by
        exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hd
      simpa using this.const_mul (2 * K)
    refine squeeze_zero (fun j => integral_nonneg fun z => abs_nonneg _) (fun j => ?_)
      (by simpa using h1.add h2)
    have hi : IntegrableOn (fun z => |H j z - g (r z)|) (E j) ν := by
      refine Integrable.of_bound (C := 2 * K) ((hHm j).sub (hgr (hrj j))).norm
        (.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      have := abs_le.1 (hH j z); have := abs_le.1 (hgK (r z))
      rw [abs_le]; constructor <;> linarith
    rw [← integral_inter_add_sdiff₀ hE' hi]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [integral_indicator₀ ((hE j).mono_ac Measure.restrict_le_self.absolutelyContinuous),
        Measure.restrict_restrict₀ ((hE j).mono_ac Measure.restrict_le_self.absolutelyContinuous)]
    · have hfin : ν (E j \ E') < ⊤ := (measure_mono sdiff_subset).trans_lt (hfj j).lt_top
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine norm_setIntegral_le_of_norm_le_const hfin fun z _ => ?_
      rw [Real.norm_eq_abs, abs_abs]
      have := abs_le.1 (hH j z); have := abs_le.1 (hgK (r z))
      rw [abs_le]; constructor <;> linarith
  have hdiff : Tendsto (fun j => (∫ z in E j, f (S j z) * H j z ∂ν) -
      ∫ z in E j, f (S j z) * g (r z) ∂ν) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) (by simpa using hz.const_mul C)
    have i1 : Integrable (fun z => f (S j z) * H j z) (ν.restrict (E j)) :=
      Integrable.of_bound (C := C * K) ((hfm j).mul (hHm j)) (.of_forall fun z => by
        rw [norm_mul]; exact mul_le_mul (hfC _) (hH _ _) (norm_nonneg _) hC)
    have i2 : Integrable (fun z => f (S j z) * g (r z)) (ν.restrict (E j)) :=
      Integrable.of_bound (C := C * K) ((hfm j).mul (hgr (hrj j))) (.of_forall fun z => by
        rw [norm_mul]; exact mul_le_mul (hfC _) (hgK _) (norm_nonneg _) hC)
    have i3 : Integrable (fun z => |H j z - g (r z)|) (ν.restrict (E j)) :=
      Integrable.of_bound (C := 2 * K) ((hHm j).sub (hgr (hrj j))).norm (.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_abs]
        have := abs_le.1 (hH j z); have := abs_le.1 (hgK (r z))
        rw [abs_le]; constructor <;> linarith)
    rw [← integral_sub i1 i2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (i3.const_mul C) (.of_forall fun z => ?_)
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hfC _) (norm_nonneg _)
  simpa using hdiff.add hB
end

end CriticalFK.P594
