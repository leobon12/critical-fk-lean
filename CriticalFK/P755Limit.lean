import CriticalFK.P755Raw
import CriticalFK.P755Mass

/-! The law of a killed path which is the local limit of corner paths. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P755
open S07 F04

variable {J : Finset ℝ≥0} {T : ℝ≥0} {δ : ℝ} {f : (J → ℝ × ℝ) →ᵇ ℝ≥0}

/-- The test on killed paths, zero after death. -/
def liveTest (J : Finset ℝ≥0) (T : ℝ≥0) (δ : ℝ) (f : (J → ℝ × ℝ) →ᵇ ℝ≥0) :
    CornerPath → ℝ≥0∞ :=
  {v : CornerPath | (T : ℝ≥0∞) < v.1}.indicator fun v => test J T δ f v.2.val

theorem measurableSet_live (T : ℝ≥0) :
    MeasurableSet {v : CornerPath | (T : ℝ≥0∞) < v.1} :=
  measurableSet_lt measurable_const measurable_fst

theorem measurable_liveTest : Measurable (liveTest J T δ f) :=
  (measurable_test.comp (measurable_subtype_coe.comp measurable_snd)).indicator
    (measurableSet_live T)

theorem liveTest_le (v : CornerPath) : liveTest J T δ f v ≤ (nndist f 0 : ℝ≥0∞) :=
  indicator_le (fun _ _ => test_le _) v

theorem lintegral_liveTest (Q : Measure CornerPath) :
    ∫⁻ v, liveTest J T δ f v ∂Q =
      ∫⁻ v in {v | (T : ℝ≥0∞) < v.1}, test J T δ f v.2.val ∂Q :=
  lintegral_indicator (measurableSet_live T) _

/-- Pointwise convergence while the limit path is alive. -/
theorem liveTest_tendsto {v : CornerPath} (hv : CornerRegular v)
    {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 0)) {vn : ℕ → CornerPath}
    (hvn : ∀ n, CornerRegular (vn n))
    (hlocal : ∀ᶠ n in atTop, ∀ t ≤ T,
      (vn n).2.val t = ((v.2.val t).1 + q n, (v.2.val t).2 - q n))
    (hT : (T : ℝ≥0∞) < v.1) :
    Tendsto (fun n => liveTest J T δ f (vn n)) atTop (𝓝 (liveTest J T δ f v)) := by
  have hq0 := hv.2.2.2.1 T hT
  have hr : ∀ᶠ n in atTop, (if δ < (v.2.val T).1 + (v.2.val T).2 then
      (f (fun j => ((v.2.val (min j T)).1 + q n, (v.2.val (min j T)).2 - q n)) : ℝ≥0∞)
      else 0) = liveTest J T δ f (vn n) := by
    filter_upwards [hlocal] with n hn
    have hsum : ((vn n).2.val T).1 + ((vn n).2.val T).2 =
        (v.2.val T).1 + (v.2.val T).2 := by
      rw [hn T le_rfl]; ring
    have hl : (T : ℝ≥0∞) < (vn n).1 := by
      by_contra hc
      have h0 := (hvn n).2.2.2.2.2.1 T (not_lt.1 hc)
      rw [h0] at hsum
      have := add_pos hq0.1 hq0.2
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero] at hsum
      linarith
    rw [liveTest, indicator_of_mem (show vn n ∈ {v : CornerPath | (T : ℝ≥0∞) < v.1} from hl),
      test, hsum]
    have : (fun j : J => (vn n).2.val (min j T)) =
        fun j : J => ((v.2.val (min j T)).1 + q n, (v.2.val (min j T)).2 - q n) :=
      funext fun j => hn _ (min_le_right _ _)
    rw [this]
  refine Tendsto.congr' hr ?_
  rw [liveTest, indicator_of_mem (show v ∈ {v : CornerPath | (T : ℝ≥0∞) < v.1} from hT), test]
  split_ifs
  · refine ENNReal.tendsto_coe.2 ((f.continuous.tendsto _).comp ?_)
    refine tendsto_pi_nhds.2 fun j => ?_
    have h1 := (tendsto_const_nhds (x := (v.2.val (min j T)).1)).add hq
    have h2 := (tendsto_const_nhds (x := (v.2.val (min j T)).2)).sub hq
    simpa using h1.prodMk_nhds h2
  · exact tendsto_const_nhds

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → CornerPath}

/-- The tests of the limit path are those of the corner law. -/
theorem limit_test [IsProbabilityMeasure μ] (htail : P471.CornerTailControl)
    {Xn : ℕ → Ω → CornerPath} (hX : AEMeasurable X μ) (hXn : ∀ n, AEMeasurable (Xn n) μ)
    {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) {zn : ℕ → ℝ × ℝ}
    (hzn : ∀ n, zn n ∈ positiveQuadrant)
    (hsum : ∀ n, (zn n).1 + (zn n).2 = z.1 + z.2) (hlim : Tendsto zn atTop (𝓝 z))
    (hlaw : ∀ n, μ.map (Xn n) = cornerLaw (zn n))
    (hreg : ∀ᵐ w ∂μ, CornerRegular (X w))
    {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 0))
    (hlocal : ∀ᵐ w ∂μ, ∀ S : ℝ≥0, (S : ℝ≥0∞) < (X w).1 → ∀ᶠ n in atTop, ∀ t ≤ S,
      (Xn n w).2.val t = (((X w).2.val t).1 + q n, ((X w).2.val t).2 - q n))
    (T : ℝ≥0) (hδ : 0 < δ) (f : (J → ℝ × ℝ) →ᵇ ℝ≥0) :
    ∫⁻ v, liveTest J T δ f v ∂μ.map X = ∫⁻ v, liveTest J T δ f v ∂cornerLaw z := by
  obtain ⟨φ, hφ, hout⟩ := exists_outlive_tendsto htail hX hXn hz hzn hlim hlaw hreg
    hlocal T hδ
  have hregn : ∀ᵐ w ∂μ, ∀ n, CornerRegular (Xn n w) := by
    refine ae_all_iff.2 fun n => ae_of_ae_map (hXn n) ?_
    rw [hlaw]
    exact (P149.L5_1_of.2 _ (hzn n)).2.1
  let F := fun n w => liveTest J T δ f (Xn n w)
  let A : Set Ω := {w | (T : ℝ≥0∞) < (X w).1}
  have hA : NullMeasurableSet A μ := nullMeasurableSet_lt aemeasurable_const hX.fst
  have hF : ∀ n, AEMeasurable (F n) μ := fun n =>
    measurable_liveTest.comp_aemeasurable (hXn n)
  let C : ℝ≥0∞ := (nndist f 0 : ℝ≥0∞)
  -- the part where the limit path is alive
  have hG : Tendsto (fun n => ∫⁻ w, A.indicator (F n) w ∂μ) atTop
      (𝓝 (∫⁻ w, liveTest J T δ f (X w) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => C)
      (fun n => (hF n).indicator₀ hA)
      (fun n => .of_forall fun w => indicator_le (fun _ _ => liveTest_le _) w) ?_ ?_
    · rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.coe_ne_top
    · filter_upwards [hreg, hregn, hlocal] with w hr hrn hl
      by_cases hT : w ∈ A
      · simp only [indicator_of_mem hT]
        exact liveTest_tendsto hr hq hrn (hl T hT) hT
      · simp only [indicator_of_notMem hT]
        rw [liveTest, indicator_of_notMem (show X w ∉ {v : CornerPath | (T : ℝ≥0∞) < v.1}
          from hT)]
        exact tendsto_const_nhds
  -- the raw limit
  have hI : Tendsto (fun n => ∫⁻ w, F n w ∂μ) atTop
      (𝓝 (∫⁻ v, liveTest J T δ f v ∂cornerLaw z)) := by
    have h := corner_test_tendsto (J := J) (T := T) (f := f) hz hzn hsum hlim hδ
    simp only [← lintegral_liveTest] at h
    refine h.congr fun n => ?_
    rw [← hlaw, lintegral_map' measurable_liveTest.aemeasurable (hXn n)]
  have hle : ∀ n, ∫⁻ w, F n w ∂μ ≤
      (∫⁻ w, A.indicator (F n) w ∂μ) + C * μ (outlive X (Xn n) T δ) := by
    intro n
    have hB := outlive_nullMeasurable (T := T) (δ := δ) hX (hXn n)
    rw [← lintegral_indicator_const₀ hB C, ← lintegral_add_left' ((hF n).indicator₀ hA)]
    refine lintegral_mono fun w => ?_
    by_cases hT : w ∈ A
    · simp only [indicator_of_mem hT]
      exact le_self_add
    · simp only [indicator_of_notMem hT, zero_add]
      by_cases hB : w ∈ outlive X (Xn n) T δ
      · rw [indicator_of_mem hB]
        exact liveTest_le _
      · have h0 : F n w = 0 := by
          refine indicator_apply_eq_zero.2 fun hl => ite_eq_right fun hd => hB ⟨hT, hl, hd⟩
        rw [h0]
        exact zero_le
  have hup : Tendsto (fun k => (∫⁻ w, A.indicator (F (φ k)) w ∂μ) +
      C * μ (outlive X (Xn (φ k)) T δ)) atTop (𝓝 (∫⁻ w, liveTest J T δ f (X w) ∂μ)) := by
    have h := (hG.comp hφ.tendsto_atTop).add
      (ENNReal.Tendsto.const_mul hout (Or.inr (show C ≠ ⊤ from ENNReal.coe_ne_top)))
    simpa only [mul_zero, add_zero, Function.comp_def] using h
  have hsq := tendsto_of_tendsto_of_tendsto_of_le_of_le (hG.comp hφ.tendsto_atTop) hup
    (fun k => lintegral_mono fun w => indicator_le_self' (fun _ _ => zero_le) w)
    (fun k => hle (φ k))
  rw [lintegral_map' measurable_liveTest.aemeasurable hX]
  exact tendsto_nhds_unique hsq (hI.comp hφ.tendsto_atTop)

/-- The cutoff at small total length is removed. -/
theorem cutoff_tendsto {Q : Measure CornerPath} [IsFiniteMeasure Q]
    (hr : ∀ᵐ v ∂Q, Lively v) (T : ℝ≥0) (f : (J → ℝ × ℝ) →ᵇ ℝ≥0) :
    Tendsto (fun m : ℕ => ∫⁻ v, liveTest J T (1 / ((m : ℝ) + 1)) f v ∂Q) atTop
      (𝓝 (∫⁻ v in {v | (T : ℝ≥0∞) < v.1}, (f fun j => v.2.val (min j T)) ∂Q)) := by
  rw [← lintegral_indicator (measurableSet_live T)]
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => (nndist f 0 : ℝ≥0∞))
    (fun n => measurable_liveTest.aemeasurable) (fun n => .of_forall liveTest_le) ?_ ?_
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  · filter_upwards [hr] with v hv
    by_cases hT : v ∈ {v : CornerPath | (T : ℝ≥0∞) < v.1}
    · simp only [liveTest, indicator_of_mem hT]
      have hp : 0 < (v.2.val T).1 + (v.2.val T).2 :=
        add_pos (hv.2.2.1 T hT).1 (hv.2.2.1 T hT).2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds hp)] with m hm
      exact (ite_eq_left hm).symm
    · simp only [liveTest, indicator_of_notMem hT]
      exact tendsto_const_nhds

/-- Tests before death identify the prefix laws. -/
theorem prefix_eq {Q R : Measure CornerPath} [IsFiniteMeasure Q] [IsFiniteMeasure R]
    (hQ : ∀ᵐ v ∂Q, Lively v) (hR : ∀ᵐ v ∂ R, Lively v) (T : ℝ≥0)
    (h : ∀ (J : Finset ℝ≥0) (f : (J → ℝ × ℝ) →ᵇ ℝ≥0) (δ : ℝ), 0 < δ →
      ∫⁻ v, liveTest J T δ f v ∂Q = ∫⁻ v, liveTest J T δ f v ∂ R) :
    (Q.restrict {v | (T : ℝ≥0∞) < v.1}).map (fun v => stoppedPrefix T v.2.val) =
      (R.restrict {v | (T : ℝ≥0∞) < v.1}).map (fun v => stoppedPrefix T v.2.val) := by
  have hm : Measurable fun v : CornerPath => stoppedPrefix T v.2.val :=
    (measurable_stoppedPrefix T).comp (measurable_subtype_coe.comp measurable_snd)
  let P := fun J : Finset ℝ≥0 =>
    ((R.restrict {v | (T : ℝ≥0∞) < v.1}).map (fun v => stoppedPrefix T v.2.val)).map J.restrict
  refine IsProjectiveLimit.unique (P := P) (fun J => ?_) (fun J => rfl)
  have hJ : Measurable (J.restrict (π := fun _ : ℝ≥0 => ℝ × ℝ)) := J.measurable_restrict
  change Measure.map J.restrict _ = Measure.map J.restrict _
  rw [Measure.map_map hJ hm, Measure.map_map hJ hm]
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  have hf : Measurable fun x : J → ℝ × ℝ => (f x : ℝ≥0∞) :=
    f.continuous.measurable.coe_nnreal_ennreal
  rw [lintegral_map hf (hJ.comp hm), lintegral_map hf (hJ.comp hm)]
  refine tendsto_nhds_unique (cutoff_tendsto hQ T f) ?_
  refine (cutoff_tendsto hR T f).congr fun m => ?_
  exact (h J f _ (by positivity)).symm

/-- **A local limit of corner paths, regular at its own end, is a corner path.** -/
theorem limit_law [IsProbabilityMeasure μ] (htail : P471.CornerTailControl)
    {Xn : ℕ → Ω → CornerPath} (hX : AEMeasurable X μ) (hXn : ∀ n, AEMeasurable (Xn n) μ)
    {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) {zn : ℕ → ℝ × ℝ}
    (hzn : ∀ n, zn n ∈ positiveQuadrant)
    (hsum : ∀ n, (zn n).1 + (zn n).2 = z.1 + z.2) (hlim : Tendsto zn atTop (𝓝 z))
    (hlaw : ∀ n, μ.map (Xn n) = cornerLaw (zn n))
    (hregX : ∀ᵐ w ∂μ, CornerRegular (X w))
    {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 0))
    (hstart : ∀ n, zn n = (z.1 + q n, z.2 - q n))
    (hlocal : ∀ᵐ w ∂μ, ∀ S : ℝ≥0, (S : ℝ≥0∞) < (X w).1 → ∀ᶠ n in atTop, ∀ t ≤ S,
      (Xn n w).2.val t = (((X w).2.val t).1 + q n, ((X w).2.val t).2 - q n)) :
    μ.map X = cornerLaw z := by
  have hc := P149.L5_1_of.2 z hz
  have := hc.1.1
  have : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have hreg := ae_map_lively hX hregX
  have hzero : ∀ᵐ v ∂μ.map X, v.2.val 0 = z := by
    refine (ae_map_iff hX (measurableSet_eq_fun (measurable_value 0) measurable_const)).2 ?_
    have hn : ∀ᵐ w ∂μ, ∀ n, (Xn n w).2.val 0 = zn n := by
      refine ae_all_iff.2 fun n =>
        ae_of_ae_map (p := fun v : CornerPath => v.2.val 0 = zn n) (hXn n) ?_
      rw [hlaw]
      exact (P149.L5_1_of.2 _ (hzn n)).1.2.2.1.mono fun v hv => hv.1
    filter_upwards [hregX, hlocal, hn] with w hr hl hn
    obtain ⟨n, h⟩ := (hl 0 (by simpa using hr.1)).exists
    have h' := (h 0 le_rfl).symm.trans ((hn n).trans (hstart n))
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    dsimp only at h1 h2
    exact Prod.ext (by linarith) (by linarith)
  refine P149.cornerTransform_unique (P := rawCauchyLaw) ⟨this, hc.1.2.1, ?_, fun T => ?_⟩ hc.1
  · filter_upwards [hzero, hreg] with v h0 hr
    exact ⟨h0, hr⟩
  · rw [← hc.1.2.2.2 T]
    exact prefix_eq hreg (hc.2.1.mono fun v hv =>
      ⟨hv.1, hv.2.1, hv.2.2.2.1, hv.2.2.2.2.2.1⟩) T fun J f δ hδ =>
      limit_test htail hX hXn hz hzn hsum hlim hlaw hregX hq hlocal T hδ f

#print axioms limit_law
end CriticalFK.P755
