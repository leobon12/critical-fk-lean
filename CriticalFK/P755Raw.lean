import CriticalFK.P149CornerLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Continuity in the start, along starts of one total length, of the corner
laws tested on finitely many coordinates at times before the lifetime. The
cutoff at total length `δ` makes the surviving densities uniformly bounded. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P755
open S07 F04

/-- A test of finitely many coordinates before `T`, off small total length at `T`. -/
def test (J : Finset ℝ≥0) (T : ℝ≥0) (δ : ℝ) (f : (J → ℝ × ℝ) →ᵇ ℝ≥0)
    (w : CoordinatePath) : ℝ≥0∞ :=
  if δ < (w T).1 + (w T).2 then (f (fun j => w (min j T)) : ℝ≥0∞) else 0

variable {J : Finset ℝ≥0} {T : ℝ≥0} {δ : ℝ} {f : (J → ℝ × ℝ) →ᵇ ℝ≥0}

theorem measurable_reads (J : Finset ℝ≥0) (T : ℝ≥0) :
    Measurable fun w : CoordinatePath => fun j : J => w (min j T) :=
  Measurable.of_eval fun j => measurable_pi_apply (min (j : ℝ≥0) T)

theorem measurable_test : Measurable (test J T δ f) := by
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt measurable_const
      ((measurable_pi_apply T).fst.add (measurable_pi_apply T).snd)
  · exact (f.continuous.measurable.comp (measurable_reads J T)).coe_nnreal_ennreal

theorem coe_le (f : (J → ℝ × ℝ) →ᵇ ℝ≥0) (x : J → ℝ × ℝ) :
    (f x : ℝ≥0∞) ≤ (nndist f 0 : ℝ≥0∞) :=
  ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f x)

theorem test_le (w : CoordinatePath) : test J T δ f w ≤ (nndist f 0 : ℝ≥0∞) := by
  unfold test
  split_ifs
  · exact coe_le f _
  · exact zero_le

theorem test_prefix (w : CoordinatePath) :
    test J T δ f (stoppedPrefix T w) = test J T δ f w := by
  simp [test, stoppedPrefix]

theorem survives_iff (z : ℝ × ℝ) (w : CadlagPath) (T : ℝ≥0) :
    (T : ℝ≥0∞) < quadrantExit (translatedPath z w) ↔
      ∀ t ≤ T, translatedPath z w t ∈ positiveQuadrant := by
  constructor
  · intro h t ht
    by_contra hn
    have : quadrantExit (translatedPath z w) ≤ t :=
      iInf_le (fun t : {t : ℝ≥0 // translatedPath z w t ∉ positiveQuadrant} =>
        (t.val : ℝ≥0∞)) ⟨t, hn⟩
    exact absurd (h.trans_le this) (not_lt.2 (ENNReal.coe_le_coe.2 ht))
  · intro h
    have ho : IsOpen positiveQuadrant :=
      (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_const continuous_snd)
    have hr : Tendsto (translatedPath z w) (𝓝[>] T) (𝓝 (translatedPath z w T)) :=
      tendsto_const_nhds.add (w.2.isRightContinuous T)
    obtain ⟨b, hb, hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
      (hr (ho.mem_nhds (h T le_rfl)))
    refine (ENNReal.coe_lt_coe.2 hb).trans_le (le_iInf fun t => ?_)
    refine ENNReal.coe_le_coe.2 (not_lt.1 fun ht => t.2 ?_)
    rcases le_or_gt t.1 T with h' | h'
    · exact h _ h'
    · exact hs ⟨h', ht⟩

/-- A test of the surviving part of a corner law, on the raw process. -/
theorem corner_test {P : Measure CadlagPath} [SFinite P] {z : ℝ × ℝ}
    {Q : Measure LifetimePath} (hQ : F04.IsCornerTransform P z Q) :
    ∫⁻ v in {v | (T : ℝ≥0∞) < v.1}, test J T δ f v.2.val ∂Q =
      ∫⁻ w, survivingDensity z T w * test J T δ f (translatedPath z w) ∂P := by
  have h1 : Measurable fun v : LifetimePath => stoppedPrefix T v.2.val :=
    (measurable_stoppedPrefix T).comp (measurable_subtype_coe.comp measurable_snd)
  have h2 : Measurable fun w : CadlagPath => stoppedPrefix T (translatedPath z w) :=
    (measurable_stoppedPrefix T).comp (measurable_translatedPath z)
  have h := congrArg (fun m => ∫⁻ w, test J T δ f w ∂m) (hQ.2.2.2 T)
  simp only [lintegral_map measurable_test h1, lintegral_map measurable_test h2,
    test_prefix] at h
  exact h.trans (lintegral_withDensity_eq_lintegral_mul₀
    (aemeasurable_survivingDensity P z T)
    (measurable_test.comp (measurable_translatedPath z)).aemeasurable)

theorem density_test_le {s : ℝ} {z : ℝ × ℝ} (hz : z.1 + z.2 = s) (hδ : 0 < δ)
    (w : CadlagPath) :
    survivingDensity z T w * test J T δ f (translatedPath z w) ≤
      ENNReal.ofReal (s ^ 2 * (1 / δ ^ 2)) * (nndist f 0 : ℝ≥0∞) := by
  by_cases h : δ < (translatedPath z w T).1 + (translatedPath z w T).2
  · refine mul_le_mul' ?_ (test_le _)
    unfold survivingDensity cornerH
    split_ifs
    · rw [hz]
      apply ENNReal.ofReal_le_ofReal
      gcongr
    · simp
    · exact zero_le
  · simp [test, h]

/-- The integrands converge at each path which keeps away from the axes. -/
theorem density_test_tendsto {z : ℝ × ℝ} {zn : ℕ → ℝ × ℝ}
    (hsum : ∀ n, (zn n).1 + (zn n).2 = z.1 + z.2) (hlim : Tendsto zn atTop (𝓝 z))
    (w : CadlagPath) {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ t ≤ T, ε ≤ |z.1 + (w.val t).1| ∧ ε ≤ |z.2 + (w.val t).2|) :
    Tendsto (fun n => survivingDensity (zn n) T w * test J T δ f (translatedPath (zn n) w))
      atTop (𝓝 (survivingDensity z T w * test J T δ f (translatedPath z w))) := by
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
  have hiff : ∀ᶠ n in atTop, ∀ t ≤ T,
      (translatedPath (zn n) w t ∈ positiveQuadrant ↔
        translatedPath z w t ∈ positiveQuadrant) := by
    filter_upwards [h1, h2] with n h1 h2 t ht
    exact and_congr (key _ _ _ h1 (hgap t ht).1) (key _ _ _ h2 (hgap t ht).2)
  by_cases hs : (T : ℝ≥0∞) < quadrantExit (translatedPath z w)
  · have hq := (survives_iff z w T).1 hs
    have hperim : ∀ n, (translatedPath (zn n) w T).1 + (translatedPath (zn n) w T).2 =
        (translatedPath z w T).1 + (translatedPath z w T).2 := by
      intro n
      have := hsum n
      simp only [translatedPath, Prod.fst_add, Prod.snd_add]
      linarith
    have hd : ∀ᶠ n in atTop, survivingDensity (zn n) T w = survivingDensity z T w := by
      filter_upwards [hiff] with n hn
      have hs' : (T : ℝ≥0∞) < quadrantExit (translatedPath (zn n) w) :=
        (survives_iff _ w T).2 fun t ht => (hn t ht).2 (hq t ht)
      simp only [survivingDensity, ite_eq_left hs, ite_eq_left hs', cornerH, ite_eq_left (hq T le_rfl),
        ite_eq_left ((hn T le_rfl).2 (hq T le_rfl)), hperim n, hsum n]
    have ht : Tendsto (fun n => test J T δ f (translatedPath (zn n) w)) atTop
        (𝓝 (test J T δ f (translatedPath z w))) := by
      unfold test
      simp only [hperim]
      split_ifs
      · refine ENNReal.tendsto_coe.2 ((f.continuous.tendsto _).comp ?_)
        exact tendsto_pi_nhds.2 fun j => hlim.add_const _
      · exact tendsto_const_nhds
    have hfin : survivingDensity z T w ≠ ⊤ := by
      unfold survivingDensity
      rw [ite_eq_left hs]
      exact ENNReal.ofReal_ne_top
    exact (ENNReal.Tendsto.const_mul ht (Or.inr hfin)).congr'
      (hd.mono fun n hn => by dsimp only; rw [hn])
  · have h0 : survivingDensity z T w = 0 := ite_eq_right hs
    rw [h0, zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hiff] with n hn
    have hs' : ¬ (T : ℝ≥0∞) < quadrantExit (translatedPath (zn n) w) := fun h =>
      hs ((survives_iff z w T).2 fun t ht => (hn t ht).1 ((survives_iff _ w T).1 h t ht))
    rw [show survivingDensity (zn n) T w = 0 from ite_eq_right hs', zero_mul]

theorem corner_test_tendsto {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant)
    {zn : ℕ → ℝ × ℝ} (hzn : ∀ n, zn n ∈ positiveQuadrant)
    (hsum : ∀ n, (zn n).1 + (zn n).2 = z.1 + z.2)
    (hlim : Tendsto zn atTop (𝓝 z)) (hδ : 0 < δ) :
    Tendsto (fun n => ∫⁻ v in {v | (T : ℝ≥0∞) < v.1}, test J T δ f v.2.val ∂cornerLaw (zn n))
      atTop (𝓝 (∫⁻ v in {v | (T : ℝ≥0∞) < v.1}, test J T δ f v.2.val ∂cornerLaw z)) := by
  have hP := P149.L5_1_of.1
  have := hP.1
  rw [corner_test (P149.L5_1_of.2 z hz).1]
  simp_rw [fun n => corner_test (J := J) (T := T) (δ := δ) (f := f)
    (P149.L5_1_of.2 _ (hzn n)).1]
  refine tendsto_lintegral_of_dominated_convergence'
    (fun _ => ENNReal.ofReal ((z.1 + z.2) ^ 2 * (1 / δ ^ 2)) * (nndist f 0 : ℝ≥0∞))
    (fun n => (aemeasurable_survivingDensity _ _ T).mul
      (measurable_test.comp (measurable_translatedPath _)).aemeasurable)
    (fun n => .of_forall fun w => density_test_le (hsum n) hδ w) ?_ ?_
  · rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
  · filter_upwards [F04.Boundary.raw_axes_avoided hP hz] with w hw
    obtain ⟨ε, hε, h⟩ := hw.2 T
    exact density_test_tendsto hsum hlim w hε h

#print axioms corner_test_tendsto
end CriticalFK.P755
