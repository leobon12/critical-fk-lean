import CriticalFK.P40DiskProcess

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint LQGMetric
open IGBlueprint.Lib MoT.S03F1 MoT.S03A1A

namespace CriticalFK.P40

lemma disk_test_cov_error (a : ℂ) (R : ℝ) (J : Set ℂ) (B : ℝ)
    (hB : ∀ u ∈ J, ∀ v ∈ J, |zbg a R u v| ≤ B)
    (p q : Test (S01.diskWindow a R))
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp1 : ∫ x, p x = 1) (hq1 : ∫ x, q x = 1)
    (hps : tsupport (p : ℂ → ℝ) ⊆ J) (hqs : tsupport (q : ℂ → ℝ) ⊆ J) :
    |QuantumZipper.zeroGFFTestCov (points (S01.diskWindow a R)) p q - logCov p q| ≤ B := by
  have hk : Ker (S01.diskWindow a R) (zbK a R) := (split_zb a R).ker
  rw [disk_test_cov, ← pair_logCov,
    pair_prod hk p q, pair_prod (ker_kerC (S01.diskWindow a R)) p q,
    ← integral_sub (hk.int p q) ((ker_kerC (S01.diskWindow a R)).int p q),
    ← Real.norm_eq_abs]
  have hi := ((integrable_test p).mul_prod (integrable_test q)).const_mul B
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun v => ?_)).trans ?_
  · simp only [zbK_eq, kerC]
    have he : (-Real.log ‖v.1 - v.2‖ - zbg a R v.1 v.2) * p v.1 * q v.2 -
        -Real.log ‖v.1 - v.2‖ * p v.1 * q v.2 = -zbg a R v.1 v.2 * (p v.1 * q v.2) := by ring
    rw [he, norm_mul, Real.norm_eq_abs (p v.1 * q v.2),
      abs_of_nonneg (mul_nonneg (hp _) (hq _)), norm_neg, Real.norm_eq_abs]
    by_cases hvp : p v.1 = 0
    · simp [hvp]
    by_cases hvq : q v.2 = 0
    · simp [hvq]
    exact mul_le_mul_of_nonneg_right
      (hB _ (hps (subset_closure hvp)) _ (hqs (subset_closure hvq))) (mul_nonneg (hp _) (hq _))
  · rw [integral_const_mul, integral_prod_mul, hp1, hq1, mul_one, mul_one]

lemma compact_disk_buffer (a : ℂ) (R : ℝ) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ ball a R) :
    ∃ η > 0, ∃ J : Set ℂ, IsCompact J ∧ J ⊆ ball a R ∧
      (∀ x ∈ K, closedBall x η ⊆ J) ∧
      ∃ B : ℝ, ∀ u ∈ J, ∀ v ∈ J, |zbg a R u v| ≤ B := by
  obtain ⟨η, hη, hbuf⟩ := hK.exists_cthickening_subset_open isOpen_ball hKU
  let J := cthickening η K
  have hJ : IsCompact J := hK.cthickening
  have hc : ContinuousOn (fun p : ℂ × ℂ => -zbg a R p.1 p.2) (J ×ˢ J) :=
    (split_zb a R).gc.mono (prod_mono hbuf hbuf)
  obtain ⟨B, hB⟩ := (hJ.prod hJ).exists_bound_of_continuousOn hc
  refine ⟨η, hη, J, hJ, hbuf, ?_, B, ?_⟩
  · intro x hx y hy
    exact mem_cthickening_of_dist_le y x η K hx hy
  · intro u hu v hv
    simpa only [norm_neg, Real.norm_eq_abs] using hB (u, v) ⟨hu, hv⟩

end CriticalFK.P40
