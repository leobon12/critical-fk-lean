import CriticalFK.P41Conditioning

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P41
open S31 MoT.S04L1

lemma below_after_bound {δ R b K : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hb : 0 < b) (hK : 0 < K) {t : ℝ≥0} (ht : 0 < t) :
    condPosFrom 1 δ R (shiftPath t ⁻¹' below b) ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * K) + b / K) := by
  letI := isProbabilityMeasure' 1 δ R
  have hS : MeasurableSet {w : MoT.HalfPath | w t < K} := measurable_eval t measurableSet_Iio
  refine (below_after_le (by norm_num : (0 : ℝ) < 1) hδ hb hR ht).trans ?_
  calc
    _ ≤ ∫⁻ w, ({w : MoT.HalfPath | w t < K}.indicator 1 w + ENNReal.ofReal (b / K))
        ∂condPosFrom 1 δ R := by
      apply lintegral_mono
      intro w
      dsimp only
      by_cases hw : w t < K
      · rw [indicator_of_mem (show w ∈ {w : MoT.HalfPath | w t < K} from hw)]
        exact (min_le_left _ _).trans le_self_add
      · rw [indicator_of_notMem (show w ∉ {w : MoT.HalfPath | w t < K} from hw), zero_add]
        exact (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_left hb.le hK (not_lt.mp hw)))
    _ = condPosFrom 1 δ R {w | w t < K} + ENNReal.ofReal (b / K) := by
      rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hS,
        lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by
      have h := small_ball (by norm_num : (0 : ℝ) < 1) δ R K ht
      simp only [one_mul] at h
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add h le_rfl

lemma dyadic_numeric {a z : ℝ} (ha : 0 ≤ a) (hz : 1 ≤ z) (haz : 2 * a ≤ z) :
    (Real.sqrt (2 * Real.pi * (z - a)))⁻¹ * (2 * z ^ (1 / 4 : ℝ)) +
      (2 * z) ^ (1 / 8 : ℝ) / z ^ (1 / 4 : ℝ) ≤ 4 * z ^ (-1 / 8 : ℝ) := by
  have hz0 : 0 < z := by linarith
  have hza : 0 < z - a := by linarith
  have hs : z ^ (1 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi * (z - a)) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_sqrt
    nlinarith [Real.pi_gt_three]
  have he : z ^ (-1 / 4 : ℝ) ≤ z ^ (-1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
  have h1 : (Real.sqrt (2 * Real.pi * (z - a)))⁻¹ * (2 * z ^ (1 / 4 : ℝ)) ≤
      2 * z ^ (-1 / 8 : ℝ) := by
    calc
      _ ≤ (z ^ (1 / 2 : ℝ))⁻¹ * (2 * z ^ (1 / 4 : ℝ)) := by
        gcongr
      _ = 2 * z ^ (-1 / 4 : ℝ) := by
        rw [← div_eq_inv_mul, mul_div_assoc, ← Real.rpow_sub hz0]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by norm_num)
  have hb : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have h2 : (2 * z) ^ (1 / 8 : ℝ) / z ^ (1 / 4 : ℝ) ≤ 2 * z ^ (-1 / 8 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hz0.le, mul_div_assoc, ← Real.rpow_sub hz0]
    norm_num
    exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hz0.le _)
  linarith

/-- A constant barrier on one dyadic block, allowing all later visits. -/
lemma dyadic_block_bound {δ R a z : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (ha : 0 ≤ a) (hz : 1 ≤ z) (haz : 2 * a ≤ z) :
    condPosFrom 1 δ R (shiftPath (z - a).toNNReal ⁻¹' below (barrier (2 * z))) ≤
      ENNReal.ofReal (4 * z ^ (-1 / 8 : ℝ)) := by
  have hza : 0 < z - a := by linarith
  have h := below_after_bound hδ hR (b := barrier (2 * z))
    (K := z ^ (1 / 4 : ℝ)) (by unfold barrier; positivity) (by positivity)
    (Real.toNNReal_pos.mpr hza)
  simp only [Real.coe_toNNReal _ hza.le] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (dyadic_numeric ha hz haz))

/-- Visits after real time `v`, with the process's clock starting at `a`. -/
def latePath (a v : ℝ) : Set MoT.HalfPath :=
  {w | ∃ s, v ≤ s ∧ w (s - a).toNNReal < barrier s}

lemma measurableSet_latePath (a v : ℝ) : MeasurableSet (latePath a v) := by
  have h : IsOpen (latePath a v) := by
    unfold latePath
    simp only [setOf_exists, setOf_and]
    exact isOpen_iUnion fun s => (show IsOpen {w : MoT.HalfPath | v ≤ s} by
      by_cases h : v ≤ s <;> simp [h]).inter
        (isOpen_lt (continuous_eval_const _) continuous_const)
  exact h.measurableSet

lemma latePath_subset_dyadic {a v : ℝ} (ha : 0 ≤ a) (hv : 2 * a + 2 ≤ v) :
    latePath a v ⊆ ⋃ n : ℕ, shiftPath (v * 2 ^ n - a).toNNReal ⁻¹' below
      (barrier (2 * (v * 2 ^ n))) := by
  rintro w ⟨s, hs, hw⟩
  have hv0 : 0 < v := by linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ((one_le_div hv0).mpr hs)
    (by norm_num : (1 : ℝ) < 2)
  have hns : v * 2 ^ n ≤ s := by nlinarith [(le_div_iff₀ hv0).mp hn1]
  have hsn : s ≤ 2 * (v * 2 ^ n) := by
    have := (div_lt_iff₀ hv0).mp hn2
    rw [pow_succ] at this
    nlinarith
  have hn0 : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hna : a ≤ v * 2 ^ n := by nlinarith
  refine mem_iUnion.mpr ⟨n, ?_⟩
  change ∃ u : ℝ≥0, w ((v * 2 ^ n - a).toNNReal + u) < barrier (2 * (v * 2 ^ n))
  refine ⟨(s - v * 2 ^ n).toNNReal, ?_⟩
  have he : (v * 2 ^ n - a).toNNReal + (s - v * 2 ^ n).toNNReal = (s - a).toNNReal := by
    apply NNReal.eq
    simp only [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr hna),
      Real.coe_toNNReal _ (sub_nonneg.mpr hns),
      Real.coe_toNNReal _ (sub_nonneg.mpr (hna.trans hns))]
    ring
  rw [he]
  exact hw.trans_le (barrier_mono (by linarith) hsn)

def dyadicConstant : ℝ := 4 * (1 - (2 : ℝ) ^ (-1 / 8 : ℝ))⁻¹

lemma dyadicConstant_pos : 0 < dyadicConstant := by
  have h : (2 : ℝ) ^ (-1 / 8 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  unfold dyadicConstant
  positivity

lemma dyadic_rpow (v : ℝ) (hv : 0 ≤ v) (n : ℕ) :
    (v * 2 ^ n) ^ (-1 / 8 : ℝ) = v ^ (-1 / 8 : ℝ) * ((2 : ℝ) ^ (-1 / 8 : ℝ)) ^ n := by
  rw [Real.mul_rpow hv (by positivity), ← Real.rpow_natCast_mul (by norm_num),
    mul_comm (n : ℝ), Real.rpow_mul_natCast (by norm_num)]

lemma conditioned_late_bound {δ R a v : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (ha : 0 ≤ a) (hv : 2 * a + 2 ≤ v) :
    condPosFrom 1 δ R (latePath a v) ≤ ENNReal.ofReal (dyadicConstant * v ^ (-1 / 8 : ℝ)) := by
  have hv0 : 0 < v := by linarith
  have hq0 : 0 ≤ (2 : ℝ) ^ (-1 / 8 : ℝ) := by positivity
  have hq1 : (2 : ℝ) ^ (-1 / 8 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have he : ∀ n : ℕ, 4 * (v * 2 ^ n) ^ (-1 / 8 : ℝ) =
      (4 * v ^ (-1 / 8 : ℝ)) * ((2 : ℝ) ^ (-1 / 8 : ℝ)) ^ n := by
    intro n
    rw [dyadic_rpow v hv0.le n, mul_assoc]
  have hs : Summable (fun n : ℕ => 4 * (v * 2 ^ n) ^ (-1 / 8 : ℝ)) := by
    simp_rw [he]
    exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  calc
    _ ≤ condPosFrom 1 δ R (⋃ n : ℕ, shiftPath (v * 2 ^ n - a).toNNReal ⁻¹' below
        (barrier (2 * (v * 2 ^ n)))) := measure_mono (latePath_subset_dyadic ha hv)
    _ ≤ ∑' n : ℕ, condPosFrom 1 δ R (shiftPath (v * 2 ^ n - a).toNNReal ⁻¹' below
        (barrier (2 * (v * 2 ^ n)))) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (4 * (v * 2 ^ n) ^ (-1 / 8 : ℝ)) := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hn : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      exact dyadic_block_bound hδ hR ha (by nlinarith) (by nlinarith)
    _ = ENNReal.ofReal (∑' n : ℕ, 4 * (v * 2 ^ n) ^ (-1 / 8 : ℝ)) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs).symm
    _ = _ := by
      simp_rw [he]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
      congr 1
      unfold dyadicConstant
      ring

end CriticalFK.P41
