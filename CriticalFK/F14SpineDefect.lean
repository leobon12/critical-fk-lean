import CriticalFK.F14ExponentialBounds
import CriticalFK.F14VanishingDefect

namespace CriticalFK.F14
open Real Filter
open scoped ENNReal Topology

noncomputable def spineScale (p : ℕ) : ℝ :=
  2 / ((diskMeanVolume p).toReal * criticalF p)

lemma spineScale_nonneg (p : ℕ) : 0 ≤ spineScale p := by
  unfold spineScale
  exact div_nonneg (by norm_num) (mul_nonneg ENNReal.toReal_nonneg (criticalF_pos partition_finite p).le)

lemma spineScale_tendsto : Tendsto spineScale atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).div mean_volume_scaled_tendsto (by norm_num : (2 : ℝ) ≠ 0)
  norm_num only [div_self (by norm_num : (2 : ℝ) ≠ 0)] at h
  exact h

lemma spineScale_eq (p : ℕ) :
    spineScale p = (2 * vertexPotential p / diskMeanVolume p).toReal := by
  rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofNat, vertexPotential_toReal]
  unfold spineScale
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma spineKernel_real_bound {p : ℕ} (hp : 0 < p) (q : ℕ) :
    (spineKernel p q).toReal ≤ spineScale p * (pointedSpineKernel p q).toReal := by
  rw [spineScale_eq, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono _ (spineKernel_pointed_bound p q hp)
  apply ENNReal.mul_ne_top _ (pointedSpineKernel_finite p q)
  exact ENNReal.div_ne_top (ENNReal.mul_ne_top (by norm_num) (vertexPotential_finite p))
    (mean_volume_positive p hp).ne'

lemma spineKernel_finite (p q : ℕ) : spineKernel p q ≠ ⊤ :=
  ne_top_of_le_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
    ((ENNReal.le_tsum q).trans (spine_substochastic p))

lemma spineKernel_real_hasSum (p : ℕ) :
    HasSum (fun q => (spineKernel p q).toReal) (∑' q, spineKernel p q).toReal := by
  have h := ENNReal.hasSum_toReal (ne_top_of_le_ne_top
    (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) (spine_substochastic p))
  rwa [← ENNReal.tsum_toReal_eq (spineKernel_finite p)] at h

lemma spineKernel_real_mass_limit :
    Tendsto (fun p => ∑' q, (spineKernel p q).toReal) atTop (𝓝 1) := by
  have h := (ENNReal.tendsto_toReal (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).comp spine_mass_limit
  simpa only [Function.comp_def, ENNReal.toReal_one,
    (spineKernel_real_hasSum _).tsum_eq] using h

noncomputable def spineDefect (p q : ℕ) : ℝ :=
  spineScale p * (pointedSpineKernel p q).toReal - (spineKernel p q).toReal

lemma spineDefect_nonneg {p : ℕ} (hp : 0 < p) (q : ℕ) : 0 ≤ spineDefect p q :=
  sub_nonneg.mpr (spineKernel_real_bound hp q)

lemma spineDefect_summable (p : ℕ) : Summable (spineDefect p) :=
  ((pointedSpineKernel_real_hasSum p).summable.mul_left _).sub (spineKernel_real_hasSum p).summable

lemma spineDefect_mass (p : ℕ) :
    (∑' q, spineDefect p q) = spineScale p - ∑' q, (spineKernel p q).toReal := by
  unfold spineDefect
  rw [((pointedSpineKernel_real_hasSum p).summable.mul_left _).tsum_sub
    (spineKernel_real_hasSum p).summable, tsum_mul_left, (pointedSpineKernel_real_hasSum p).tsum_eq, mul_one]

lemma spineDefect_mass_tendsto :
    Tendsto (fun p => ∑' q, spineDefect p q) atTop (𝓝 0) := by
  simp_rw [spineDefect_mass]
  simpa using spineScale_tendsto.sub spineKernel_real_mass_limit

lemma spineDefect_bound :
    ∀ᶠ p : ℕ in atTop, ∀ q, spineDefect p q ≤ 2 * (pointedSpineKernel p q).toReal := by
  filter_upwards [spineScale_tendsto.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with p hp
  intro q
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (mul_le_mul_of_nonneg_right hp.le ENNReal.toReal_nonneg)

lemma spineDefect_log_tendsto :
    Tendsto (fun p => ∑' q, spineDefect p q * log ((q : ℝ) / p)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := pointed_log_second_upper
  apply vanishing_mass_test spineDefect (fun p q => log ((q : ℝ) / p)) (by positivity : 0 ≤ 2 * C)
    _ spineDefect_mass_tendsto
  filter_upwards [hb, spineDefect_bound, eventually_ge_atTop 1] with p hp hd hp1
  have hn (q : ℕ) := spineDefect_nonneg (p := p) (by omega) q
  have he (q : ℕ) : spineDefect p q * log ((q : ℝ) / p) ^ 2 ≤
      2 * ((pointedSpineKernel p q).toReal * log ((q : ℝ) / p) ^ 2) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hd q) (sq_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun q => mul_nonneg (hn q) (sq_nonneg _)) he (hp.1.mul_left 2)
  refine ⟨hn, spineDefect_summable p, hs, ?_⟩
  calc
    _ ≤ ∑' q, 2 * ((pointedSpineKernel p q).toReal * log ((q : ℝ) / p) ^ 2) :=
      hs.tsum_le_tsum he (hp.1.mul_left 2)
    _ = 2 * ∑' q, (pointedSpineKernel p q).toReal * log ((q : ℝ) / p) ^ 2 := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hp.2 (by norm_num)

end CriticalFK.F14
