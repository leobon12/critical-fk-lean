import CriticalFK.P45ProbMarkov
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P45
open S31

lemma shifted_scaled_survival (h : S31.B2_KilledDensity) (v : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => Real.sqrt T * (brownLaw (brownAlive 0 v T r)).toReal)
      atTop (𝓝 (Real.sqrt (2/Real.pi)*r)) := by
  have hshift : Tendsto (fun T : ℝ => T-v) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b+v)] with T hT
    linarith
  have hratio : Tendsto (fun T : ℝ => T/(T-v)) atTop (𝓝 1) := by
    have hh : Tendsto (fun T : ℝ => 1+v/(T-v)) atTop (𝓝 (1+0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hshift)
    norm_num at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop v] with T hT
    field_simp
    <;> ring
  have hroot : Tendsto (fun T : ℝ => Real.sqrt T / Real.sqrt (T-v)) atTop (𝓝 1) := by
    have hh := hratio.sqrt
    norm_num at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact Real.sqrt_div hT (T-v)
  have hh := hroot.mul ((survival_zero_tendsto h hr).comp hshift)
  simp only [one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop v] with T hT
  rw [alive_elapsed hT.le]
  have hs := (Real.sqrt_pos.mpr (sub_pos.mpr hT)).ne'
  simp only [Function.comp_apply]
  field_simp

lemma prefix_survival_limit (h : S31.B2_KilledDensity) {a v R : ℝ}
    (ha : 0 < a) (hav : a ≤ v) :
    Tendsto (fun T => Real.sqrt T *
      (brownLaw (brownGood 0 a v R ∩ brownAlive 0 a T R)).toReal) atTop
      (𝓝 (Real.sqrt (2/Real.pi) * brownQ 0 a v R / 2)) := by
  let A := brownGood 0 a v R
  let F := fun T w => Real.sqrt T * (brownLaw (brownAlive 0 v T (brownRho 0 a R w v))).toReal
  have hA : MeasurableSet A := P41.measurableSet_good _ _ _ _
  have hpos : ∀ w ∈ A, 0 < brownRho 0 a R w v :=
    fun w hw => P41.good_subset_alive ha hw v ⟨hav,le_rfl⟩
  have hm : ∀ T, AEStronglyMeasurable (F T) (brownLaw.restrict A) := by
    intro T
    exact ((measurable_section_prob (measurableSet_joint_alive 0 v T)).comp
      (P41.measurable_rho 0 a R v) |>.const_mul (Real.sqrt T)).aestronglyMeasurable
  have hb : ∀ᶠ T in atTop, ∀ᵐ w ∂brownLaw.restrict A,
      ‖F T w‖ ≤ 4*|brownRho 0 a R w v| := by
    filter_upwards [eventually_ge_atTop (2*v+1)] with T hT
    have hv : 0 < v := ha.trans_le hav
    have ht : v < T := by linarith
    have hs := Real.sqrt_pos.mpr (sub_pos.mpr ht)
    have hr : Real.sqrt T ≤ 2*Real.sqrt (T-v) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ T by linarith), Real.sq_sqrt (sub_nonneg.mpr ht.le),
        Real.sqrt_nonneg T, Real.sqrt_nonneg (T-v)]
    filter_upwards [ae_restrict_mem hA] with w hw
    have hp := hpos w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [F]; positivity), abs_of_pos hp]
    have hb := mul_le_mul_of_nonneg_left (simple_survival_bound h ht hp) (Real.sqrt_nonneg T)
    change F T w ≤ _ at hb
    refine hb.trans ?_
    calc
      Real.sqrt T * (2*brownRho 0 a R w v / Real.sqrt (T-v)) =
        (2*brownRho 0 a R w v * Real.sqrt T) / Real.sqrt (T-v) := by ring
      _ ≤ _ := (div_le_iff₀ hs).mpr (by nlinarith)
  have hl : ∀ᵐ w ∂brownLaw.restrict A,
      Tendsto (fun T => F T w) atTop
        (𝓝 (Real.sqrt (2/Real.pi)*brownRho 0 a R w v)) := by
    filter_upwards [ae_restrict_mem hA] with w hw
    exact shifted_scaled_survival h v (hpos w hw)
  have hd := tendsto_integral_filter_of_dominated_convergence
    (fun w => 4*|brownRho 0 a R w v|) (Eventually.of_forall hm) hb
    ((P41.integrable_rho 0 a R v).abs.const_mul 4).integrableOn hl
  have hc : (∫ w in A, Real.sqrt (2/Real.pi)*brownRho 0 a R w v ∂brownLaw) =
      Real.sqrt (2/Real.pi)*brownQ 0 a v R/2 := by
    simp only [brownQ, P41.weight_zero_drift, integral_const_mul, A]
    ring
  rw [hc] at hd
  apply hd.congr'
  filter_upwards [eventually_ge_atTop v] with T hT
  rw [prob_survival_prefix hav hT hA (good_stop le_rfl) (P41.good_subset_alive ha),
    ← integral_const_mul]

end CriticalFK.P45
