import CriticalFK.P149CornerLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! P757: along starts of one total length, the corner law of "alive at `T` with total length more than `δ`" is continuous in the start.
The cutoff makes the densities bounded, so nothing has to be known about the end of the path. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P757
open S07 F04

/-- Alive at `T`, with total length more than `δ`. -/
def live (T : ℝ≥0) (δ : ℝ) : Set CornerPath := {v | (T : ℝ≥0∞) < v.1 ∧ δ < (v.2.val T).1 + (v.2.val T).2}

/-- The total length of a coordinate path at `T` is more than `δ`. -/
def big (T : ℝ≥0) (δ : ℝ) : Set CoordinatePath := {w | δ < (w T).1 + (w T).2}

variable {T : ℝ≥0} {δ : ℝ}

theorem measurable_big : MeasurableSet (big T δ) :=
  measurableSet_lt measurable_const ((measurable_pi_apply T).fst.add (measurable_pi_apply T).snd)

theorem measurable_live : MeasurableSet (live T δ) := by
  have h : Measurable fun v : LifetimePath => v.2.val T := (measurable_pi_apply T).comp (measurable_subtype_coe.comp measurable_snd)
  exact (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const (h.fst.add h.snd))

theorem survives_iff (z : ℝ × ℝ) (w : CadlagPath) (T : ℝ≥0) :
    (T : ℝ≥0∞) < quadrantExit (translatedPath z w) ↔ ∀ t ≤ T, translatedPath z w t ∈ positiveQuadrant := by
  constructor
  · intro h t ht
    by_contra hn
    have : quadrantExit (translatedPath z w) ≤ t :=
      iInf_le (fun t : {t : ℝ≥0 // translatedPath z w t ∉ positiveQuadrant} => (t.val : ℝ≥0∞)) ⟨t, hn⟩
    exact absurd (h.trans_le this) (not_lt.2 (ENNReal.coe_le_coe.2 ht))
  · intro h
    have ho : IsOpen positiveQuadrant := (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
    have hr : Tendsto (translatedPath z w) (𝓝[>] T) (𝓝 (translatedPath z w T)) := tendsto_const_nhds.add (w.2.isRightContinuous T)
    obtain ⟨b, hb, hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hr (ho.mem_nhds (h T le_rfl)))
    refine (ENNReal.coe_lt_coe.2 hb).trans_le (le_iInf fun t => ?_)
    refine ENNReal.coe_le_coe.2 (not_lt.1 fun ht => t.2 ?_)
    rcases le_or_gt t.1 T with h' | h'
    · exact h _ h'
    · exact hs ⟨h', ht⟩

/-- The mass of `live`, on the raw process. -/
theorem live_mass {P : Measure CadlagPath} [SFinite P] {z : ℝ × ℝ} {Q : Measure LifetimePath} (hQ : F04.IsCornerTransform P z Q) :
    Q (live T δ) = ∫⁻ w, (translatedPath z ⁻¹' big T δ).indicator (survivingDensity z T) w ∂P := by
  have h1 : Measurable fun v : LifetimePath => stoppedPrefix T v.2.val :=
    (measurable_stoppedPrefix T).comp (measurable_subtype_coe.comp measurable_snd)
  have h2 : Measurable fun w : CadlagPath => stoppedPrefix T (translatedPath z w) := (measurable_stoppedPrefix T).comp (measurable_translatedPath z)
  have h := congrArg (fun m : Measure CoordinatePath => m (big T δ)) (hQ.2.2.2 T)
  simp only [Measure.map_apply h1 measurable_big, Measure.map_apply h2 measurable_big, Measure.restrict_apply (h1 measurable_big),
    withDensity_apply _ (h2 measurable_big)] at h
  have e1 : live T δ = (fun v : LifetimePath => stoppedPrefix T v.2.val) ⁻¹' big T δ ∩ {v | (T : ℝ≥0∞) < v.1} := by
    ext v; simp [live, big, stoppedPrefix, and_comm]
  have e2 : translatedPath z ⁻¹' big T δ = (fun w : CadlagPath => stoppedPrefix T (translatedPath z w)) ⁻¹' big T δ := by
    ext w; simp [big, stoppedPrefix]
  rw [e1, h, e2, lintegral_indicator (h2 measurable_big)]

theorem live_tendsto {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) {zn : ℕ → ℝ × ℝ} (hzn : ∀ n, zn n ∈ positiveQuadrant)
    (hsum : ∀ n, (zn n).1 + (zn n).2 = z.1 + z.2) (hlim : Tendsto zn atTop (𝓝 z)) (hδ : 0 < δ) :
    Tendsto (fun n => cornerLaw (zn n) (live T δ)) atTop (𝓝 (cornerLaw z (live T δ))) := by
  have hP := P149.L5_1_of.1
  have := hP.1
  rw [live_mass (P149.L5_1_of.2 z hz).1]
  simp_rw [fun n => live_mass (T := T) (δ := δ) (P149.L5_1_of.2 _ (hzn n)).1]
  have hbig : ∀ n w, translatedPath (zn n) w ∈ big T δ ↔ translatedPath z w ∈ big T δ := fun n w => by
    have := hsum n
    simp only [big, mem_ofPred_eq, translatedPath, Prod.fst_add, Prod.snd_add]
    constructor <;> intro <;> linarith
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => ENNReal.ofReal ((z.1 + z.2) ^ 2 * (1 / δ ^ 2)))
    (fun n => (aemeasurable_survivingDensity _ _ T).indicator (measurable_translatedPath _ measurable_big))
    (fun n => .of_forall fun w => ?_) ?_ ?_
  · by_cases h : translatedPath (zn n) w ∈ big T δ
    · rw [indicator_of_mem (show w ∈ translatedPath (zn n) ⁻¹' big T δ from h)]
      have h' : δ < (translatedPath (zn n) w T).1 + (translatedPath (zn n) w T).2 := h
      unfold survivingDensity cornerH
      split_ifs
      · rw [hsum n]; apply ENNReal.ofReal_le_ofReal; gcongr
      · simp
      · exact zero_le
    · rw [indicator_of_notMem (show w ∉ translatedPath (zn n) ⁻¹' big T δ from h)]; exact zero_le
  · rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top
  · filter_upwards [F04.Boundary.raw_axes_avoided hP hz] with w hw
    obtain ⟨ε, hε, hgap⟩ := hw.2 T
    have h1 : ∀ᶠ n in atTop, |(zn n).1 - z.1| < ε := by
      have := (continuous_fst.tendsto z).comp hlim
      simpa [Real.dist_eq] using Metric.tendsto_nhds.1 this ε hε
    have h2 : ∀ᶠ n in atTop, |(zn n).2 - z.2| < ε := by
      have := (continuous_snd.tendsto z).comp hlim
      simpa [Real.dist_eq] using Metric.tendsto_nhds.1 this ε hε
    have key : ∀ a b x : ℝ, |b - a| < ε → ε ≤ |a + x| → (0 < b + x ↔ 0 < a + x) := by
      intro a b x h h'
      rw [abs_lt] at h
      rcases le_abs.1 h' with h' | h' <;> constructor <;> intro <;> linarith
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1, h2] with n h1 h2
    have hq : ∀ t ≤ T, (translatedPath (zn n) w t ∈ positiveQuadrant ↔ translatedPath z w t ∈ positiveQuadrant) := fun t ht =>
      and_congr (key _ _ _ h1 (hgap t ht).1) (key _ _ _ h2 (hgap t ht).2)
    have hs : (T : ℝ≥0∞) < quadrantExit (translatedPath (zn n) w) ↔ (T : ℝ≥0∞) < quadrantExit (translatedPath z w) := by
      rw [survives_iff, survives_iff]; exact forall₂_congr hq
    have hp : (translatedPath (zn n) w T).1 + (translatedPath (zn n) w T).2 = (translatedPath z w T).1 + (translatedPath z w T).2 := by
      have := hsum n
      simp only [translatedPath, Prod.fst_add, Prod.snd_add]; linarith
    have hd : survivingDensity (zn n) T w = survivingDensity z T w := by
      simp only [survivingDensity, hs, cornerH, hq T le_rfl, hp, hsum n]
    by_cases h : translatedPath z w ∈ big T δ
    · rw [indicator_of_mem (show w ∈ translatedPath z ⁻¹' big T δ from h),
        indicator_of_mem (show w ∈ translatedPath (zn n) ⁻¹' big T δ from (hbig n w).2 h), hd]
    · rw [indicator_of_notMem (show w ∉ translatedPath z ⁻¹' big T δ from h),
        indicator_of_notMem (show w ∉ translatedPath (zn n) ⁻¹' big T δ from fun k => h ((hbig n w).1 k))]

/-- **No mass is lost**: functions which live on `S n`, converge on `S` and have `ν (S n) → ν S`. -/
theorem lint_limit {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {a : ℕ → Ω → ℝ≥0∞} {b : Ω → ℝ≥0∞}
    {S : ℕ → Set Ω} {S₀ : Set Ω} (ha : ∀ n, AEMeasurable (a n) ν) (hS : ∀ n, NullMeasurableSet (S n) ν) (hS₀ : NullMeasurableSet S₀ ν)
    (h1 : ∀ n, ∀ᵐ w ∂ν, a n w ≤ (S n).indicator 1 w) (h0 : ∀ᵐ w ∂ν, w ∉ S₀ → b w = 0)
    (hl : ∀ᵐ w ∂ν, w ∈ S₀ → (∀ᶠ n in atTop, w ∈ S n) ∧ Tendsto (fun n => a n w) atTop (𝓝 (b w)))
    (hm : Tendsto (fun n => ν (S n)) atTop (𝓝 (ν S₀))) :
    Tendsto (fun n => ∫⁻ w, a n w ∂ν) atTop (𝓝 (∫⁻ w, b w ∂ν)) := by
  have hle1 : ∀ n, ∀ᵐ w ∂ν, a n w ≤ 1 := fun n => (h1 n).mono fun w hw => hw.trans (indicator_le_self' (fun _ _ => zero_le) w)
  -- on `S₀`
  have k1 : Tendsto (fun n => ∫⁻ w in S₀, a n w ∂ν) atTop (𝓝 (∫⁻ w in S₀, b w ∂ν)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => 1) (fun n => (ha n).restrict) (fun n => ae_restrict_of_ae (hle1 n)) ?_
      ((ae_restrict_iff'₀ hS₀).2 (hl.mono fun w hw h => (hw h).2))
    rw [lintegral_one]; exact measure_ne_top _ _
  -- the part of `S n` in `S₀` has the full mass
  have k2 : Tendsto (fun n => ν (S n ∩ S₀)) atTop (𝓝 (ν S₀)) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := ν.restrict S₀) (F := fun n => (S n).indicator (1 : Ω → ℝ≥0∞)) (f := fun _ => 1) (fun _ => 1)
      (fun n => (aemeasurable_one.indicator₀ (hS n)).restrict) (fun n => .of_forall fun w => indicator_le_self' (fun _ _ => zero_le) w)
      (by rw [lintegral_one]; exact measure_ne_top _ _) ((ae_restrict_iff'₀ hS₀).2 (hl.mono fun w hw h => by
        refine tendsto_const_nhds.congr' ((hw h).1.mono fun n hn => ?_)
        exact (indicator_of_mem hn (1 : Ω → ℝ≥0∞)).symm))
    rw [lintegral_one, Measure.restrict_apply_univ] at this
    refine this.congr fun n => ?_
    rw [lintegral_indicator_one₀ ((hS n).mono_ac Measure.restrict_le_self.absolutelyContinuous),
      Measure.restrict_apply₀ ((hS n).mono_ac Measure.restrict_le_self.absolutelyContinuous)]
  have k3 : Tendsto (fun n => ν (S n \ S₀)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.sub hm k2 (.inl (measure_ne_top _ _))
    rw [tsub_self] at this
    refine this.congr fun n => ?_
    rw [← measure_inter_add_sdiff₀ (S n) hS₀, ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
  have k4 : Tendsto (fun n => ∫⁻ w in S₀ᶜ, a n w ∂ν) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k3 (fun _ => zero_le) fun n => ?_
    refine (lintegral_mono_ae (ae_restrict_of_ae (h1 n))).trans (le_of_eq ?_)
    rw [lintegral_indicator_one₀ ((hS n).mono_ac Measure.restrict_le_self.absolutelyContinuous),
      Measure.restrict_apply₀ ((hS n).mono_ac Measure.restrict_le_self.absolutelyContinuous)]; rfl
  have e0 : ∫⁻ w in S₀ᶜ, b w ∂ν = 0 := by
    rw [lintegral_congr_ae ((ae_restrict_iff'₀ hS₀.compl).2 (h0.mono fun w hw h => hw h)), lintegral_zero]
  have hc : ∀ f : Ω → ℝ≥0∞, ∫⁻ w in S₀, f w ∂ν + ∫⁻ w in S₀ᶜ, f w ∂ν = ∫⁻ w, f w ∂ν := fun f => by
    have h := Measure.restrict_inter_add_sdiff₀ (μ := ν) univ hS₀
    rw [univ_inter, ← compl_eq_univ_sdiff, Measure.restrict_univ] at h
    rw [← lintegral_add_measure, h]
  have := k1.add k4
  rw [← e0, hc] at this
  exact this.congr fun n => hc _

end CriticalFK.P757
