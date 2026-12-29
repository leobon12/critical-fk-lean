import CriticalFK.F14PointedLower
import CriticalFK.F14SpineDefect

namespace CriticalFK.F14
open Real Filter
open scoped ENNReal Topology

lemma spine_child_window_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℕ in atTop,
    c ≤ ∑' q, (spineKernel p q).toReal * childWindow p q := by
  obtain ⟨c, hc, hb⟩ := pointed_child_window_lower
  refine ⟨c / 4, by positivity, ?_⟩
  have hscale := spineScale_tendsto.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hdef := spineDefect_mass_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < c / 4 by positivity))
  filter_upwards [hb, hscale, hdef, eventually_ge_atTop 1] with p hp hsc hd hp1
  have hn (q : ℕ) := spineDefect_nonneg (p := p) (by omega) q
  have hgn (q : ℕ) : 0 ≤ spineDefect p q * childWindow p q :=
    mul_nonneg (hn q) (childWindow_bounds p q).1
  have hgb (q : ℕ) : spineDefect p q * childWindow p q ≤ spineDefect p q := by
    simpa using mul_le_mul_of_nonneg_left (childWindow_bounds p q).2 (hn q)
  have hgs := Summable.of_nonneg_of_le hgn hgb (spineDefect_summable p)
  have hgm := hgs.tsum_le_tsum hgb (spineDefect_summable p)
  have hps := (coefficient_bounded_test (pointedSpineKernel p) (by rw [pointedSpineKernel_sum])
    (childWindow p) (childWindow_bounds p)).1
  have he : (∑' q, (spineKernel p q).toReal * childWindow p q) =
      spineScale p * (∑' q, (pointedSpineKernel p q).toReal * childWindow p q) -
        ∑' q, spineDefect p q * childWindow p q := by
    have heq (q : ℕ) : (spineKernel p q).toReal * childWindow p q =
        spineScale p * ((pointedSpineKernel p q).toReal * childWindow p q) -
          spineDefect p q * childWindow p q := by unfold spineDefect; ring
    simp_rw [heq]
    rw [(hps.mul_left _).tsum_sub hgs, tsum_mul_left]
  rw [he]
  have hm := mul_le_mul_of_nonneg_left hp (spineScale_nonneg p)
  nlinarith

lemma childWindow_le_log_square {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    childWindow p q ≤ log ((q : ℝ) / p) ^ 2 := by
  unfold childWindow
  split_ifs with hq
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hqr : 8 * (q : ℝ) ≤ p := by exact_mod_cast hq.2
    have hratio : (q : ℝ) / p ≤ (4 : ℝ)⁻¹ := by
      apply (div_le_iff₀ hp0).mpr
      norm_num
      linarith
    have hl := log_le_log (div_pos hq0 hp0) hratio
    rw [log_inv] at hl
    have hf : 1 ≤ log (4 : ℝ) := log_nat_ge_one (p := 4) (by norm_num)
    nlinarith
  · exact sq_nonneg _

theorem spine_log_second_moment :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ p : ℕ in atTop,
      c ≤ ∑' q : ℕ, (spineKernel p q).toReal * (log ((q : ℝ) / p)) ^ 2 ∧
      (∑' q : ℕ, (spineKernel p q).toReal * (log ((q : ℝ) / p)) ^ 2) ≤ C := by
  obtain ⟨c, hc, hlower⟩ := spine_child_window_lower
  obtain ⟨C, hC, hupper⟩ := spine_log_second_upper
  refine ⟨c, max c C, hc, le_max_left _ _, ?_⟩
  filter_upwards [hlower, hupper, eventually_ge_atTop 1] with p hp hu hp1
  refine ⟨hp.trans ?_, hu.2.trans (le_max_right _ _)⟩
  have hs := (coefficient_bounded_test (spineKernel p) (spine_substochastic p)
    (childWindow p) (childWindow_bounds p)).1
  exact hs.tsum_le_tsum (fun q => mul_le_mul_of_nonneg_left (childWindow_le_log_square hp1 q)
    ENNReal.toReal_nonneg) hu.1

end CriticalFK.F14
