import CriticalFK.P11CircleMollifier

noncomputable section
open Set MeasureTheory Filter Topology Metric QuantumZipper IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P11
open LQGMetric (TestC bumpTest)
open LQGMetric.CircleAvg

abbrev bumpRadius (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ n

theorem bump_radius_tendsto : Tendsto bumpRadius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem bump_density_ae (n : ℕ) :
    ∀ᵐ u ∂weight volume (bumpTest n 0), ‖u‖ ≤ bumpRadius n := by
  apply ae_iff.2
  change (volume.withDensity (fun u => ENNReal.ofReal (bumpTest n 0 u)))
    {u : ℂ | ‖u‖ ≤ bumpRadius n}ᶜ = 0
  rw [withDensity_apply _ (measurableSet_le measurable_norm measurable_const).compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem (measurableSet_le measurable_norm measurable_const).compl]
    with u hu
  change ¬ ‖u‖ ≤ bumpRadius n at hu
  have he : bumpTest n 0 u = 0 := by
    rw [bumpTest_apply, ContDiffBump.normed_def, (bumpAt n 0).zero_of_le_dist, zero_div]
    change bumpRadius n ≤ dist u 0
    simpa only [dist_zero_right] using (not_le.1 hu).le
  simp only [he, ENNReal.ofReal_zero, Pi.zero_apply]

theorem circle_bump_support (n : ℕ) (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    tsupport (circBump n z r : ℂ → ℝ) ⊆ closedBall z (r + bumpRadius n) := by
  apply closure_minimal _ isClosed_closedBall
  intro w hw
  by_contra hn
  apply hw
  rw [circBump_apply, Real.circleAverage_def]
  have h0 : ∀ θ, bumpTest n (circleMap z r θ) w = 0 := by
    intro θ
    rw [bumpTest_apply, ContDiffBump.normed_def, (bumpAt n _).zero_of_le_dist, zero_div]
    have h1 : r + bumpRadius n < dist w z := not_le.1 hn
    have h2 : dist (circleMap z r θ) z = r := by
      simp [dist_eq_norm, circleMap_sub_center, abs_of_nonneg hr]
    have h3 := dist_triangle w (circleMap z r θ) z
    change bumpRadius n ≤ _
    linarith
  simp only [h0, intervalIntegral.integral_zero, smul_zero]

def bumpOnDisk (n : ℕ) (δ : ℝ) : Measure (closedBall (0 : ℂ) δ) :=
  (weight volume (bumpTest n 0)).comap Subtype.val

theorem bumpOnDisk_map {n : ℕ} {δ : ℝ} (hδ : bumpRadius n ≤ δ) :
    (bumpOnDisk n δ).map Subtype.val = weight volume (bumpTest n 0) := by
  unfold bumpOnDisk
  rw [(MeasurableEmbedding.subtype_coe measurableSet_closedBall).map_comap,
    Subtype.range_coe_subtype]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [bump_density_ae n] with u hu
  exact mem_closedBall_zero_iff.2 (hu.trans hδ)

theorem bumpOnDisk_probability {n : ℕ} {δ : ℝ} (hδ : bumpRadius n ≤ δ) :
    IsProbabilityMeasure (bumpOnDisk n δ) := by
  have := bump_density_probability n
  have h : (bumpOnDisk n δ).map Subtype.val univ = 1 := by
    rw [bumpOnDisk_map hδ, measure_univ]
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at h
  exact ⟨h⟩

theorem bumpOnDisk_ae {n : ℕ} {δ : ℝ} (hδ : bumpRadius n ≤ δ) :
    ∀ᵐ a ∂bumpOnDisk n δ, ‖a.val‖ ≤ bumpRadius n := by
  have := bumpOnDisk_probability hδ
  have h := bump_density_ae n
  rw [← bumpOnDisk_map hδ] at h
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable h

theorem circle_bump_disk_law {n : ℕ} {δ : ℝ} (hδ : bumpRadius n ≤ δ) (z : ℂ) (r : ℝ) :
    ((bumpOnDisk n δ).prod (circleUnif 0 1)).map
      (fun p : closedBall (0 : ℂ) δ × ℂ => z + p.1.val + r • p.2) =
      weight volume (circBump n z r) := by
  have := bumpOnDisk_probability hδ
  have hp := Measure.map_prod_map (bumpOnDisk n δ) (circleUnif 0 1)
    measurable_subtype_coe measurable_id
  rw [bumpOnDisk_map hδ, Measure.map_id] at hp
  rw [← circle_bump_law n z r, hp, Measure.map_map (by fun_prop)
    (measurable_subtype_coe.prodMap measurable_id)]
  rfl

end CriticalFK.P11
