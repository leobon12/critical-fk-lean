import CriticalFK.P60ChartAverage
import CriticalFK.P60LocalPair

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace CriticalFK.P60

open IGBlueprint IGBlueprint.Lib
open GaussianLQG.Realization N76_1Fin N76_1CircleIndex

/-- The LQG bump expressed in a fixed compact source disk. -/
def diskBump (t : ℝ) (n : ℕ) : Measure (closedBall (0 : ℂ) 1) :=
  ((bumpLaw n).map (fun y : ℂ => t⁻¹ • y)).comap Subtype.val

theorem diskBump_map {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : (2 : ℝ)⁻¹ ^ n ≤ t) :
    (diskBump t n).map Subtype.val = (bumpLaw n).map (fun y : ℂ => t⁻¹ • y) := by
  unfold diskBump
  rw [(MeasurableEmbedding.subtype_coe measurableSet_closedBall).map_comap,
    Subtype.range_coe_subtype]
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff (by fun_prop) measurableSet_closedBall).2
  filter_upwards [ae_bumpLaw_norm_le n] with y hy
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht)]
  exact (mul_le_mul_of_nonneg_left (hy.trans hn) (inv_nonneg.2 ht.le)).trans_eq
    (inv_mul_cancel₀ ht.ne')

theorem diskBump_probability {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : (2 : ℝ)⁻¹ ^ n ≤ t) :
    IsProbabilityMeasure (diskBump t n) := by
  have he : (diskBump t n).map Subtype.val univ = 1 := by
    rw [diskBump_map ht hn]
    exact measure_univ
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at he
  exact ⟨he⟩

theorem diskBump_scale_map {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : (2 : ℝ)⁻¹ ^ n ≤ t) :
    (diskBump t n).map (fun a => t • a.val) = bumpLaw n := by
  change (diskBump t n).map ((fun y : ℂ => t • y) ∘ Subtype.val) = _
  rw [← Measure.map_map (show Measurable (fun y : ℂ => t • y) by fun_prop)
    measurable_subtype_coe, diskBump_map ht hn, Measure.map_map (by fun_prop) (by fun_prop)]
  convert (Measure.map_id : (bumpLaw n).map id = bumpLaw n) using 1
  congr 1
  funext y
  simp [Function.comp_def, smul_smul, ht.ne']

theorem ae_diskBump_norm {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : (2 : ℝ)⁻¹ ^ n ≤ t) :
    ∀ᵐ a ∂diskBump t n, ‖t • a.val‖ ≤ (2 : ℝ)⁻¹ ^ n := by
  have h := ae_bumpLaw_norm_le n
  rw [← diskBump_scale_map ht hn] at h
  exact ae_of_ae_map (by fun_prop) h

theorem integral_diskBump {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : (2 : ℝ)⁻¹ ^ n ≤ t)
    {f : ℂ → ℝ} (hf : Measurable f) :
    ∫ a, f (t • a.val) ∂diskBump t n = ∫ y, f y ∂bumpLaw n := by
  rw [← diskBump_scale_map ht hn]
  exact (integral_map (by fun_prop) hf.aestronglyMeasurable).symm

/-- A compactly supported probability measure formed by adding a bump to a circle. -/
theorem moll_circle_mixture {t : ℝ} (ht : 0 < t) {n : ℕ}
    (hn : (2 : ℝ)⁻¹ ^ n ≤ t) (z : ℂ) (r : ℝ) :
    ((diskBump t n).prod (QuantumZipper.circleUnif 0 1)).map
      (fun p => z + t • p.1.val + r • p.2) =
      moll n (GaussianLQG.circleMeasure z r) := by
  haveI := diskBump_probability ht hn
  have hc : (QuantumZipper.circleUnif 0 1).map (fun v : ℂ => z + r • v) =
      GaussianLQG.circleMeasure z r := by
    rw [N76_1SourceMixture.circle_map]
    unfold GaussianLQG.circleMeasure QuantumZipper.circleUnif
    rw [Measure.map_smul _ (measurable_circleMap z r).aemeasurable]
    congr 1
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    rw [restrict_Ico_eq_restrict_Ioc]
  rw [moll, ← hc]
  have he : ((diskBump t n).prod (QuantumZipper.circleUnif 0 1)).map
      (fun p => (z + r • p.2, t • p.1.val)) =
      (((QuantumZipper.circleUnif 0 1).map (fun v : ℂ => z + r • v)).prod (bumpLaw n)) := by
    rw [← diskBump_scale_map ht hn, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    rw [← Measure.prod_swap (μ := diskBump t n) (ν := QuantumZipper.circleUnif 0 1),
      Measure.map_map (by fun_prop) measurable_swap]
    rfl
  rw [← he, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  dsimp
  abel

end CriticalFK.P60
