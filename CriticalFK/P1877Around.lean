import CriticalFK.P1877Tools

/-! P1877: small facts for the assembly: the way around the hole on the circle of radius 2 (`around`), and the offset (`offset`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1877
open I01 P567 H20

/-- Points of the circle are joined between the radii 1 and 4 at bounded cost. -/
theorem around {lo hi : ℕ → ℝ} (hm : Moduli lo hi) : ∃ C : ℝ, 0 < C ∧ ∀ (s : S15.Shell) (w : ℝ) (m : P02.Distance Chart), Full s → 0 < w →
    P02.IsLocalLengthMetric m → Fits lo hi s w m → ∀ y z : Chart, ‖coord s y‖ = 2 → ‖coord s z‖ = 2 →
      P02.internalDistance m (coord s ⁻¹' {v | 1 < ‖v‖ ∧ ‖v‖ < 4}) y z ≤ ENNReal.ofReal (C * w) := by
  have hz : Metric.sphere (0:ℂ) 2 ⊆ zone := fun w hw => by
    have : ‖w‖ = 2 := by simpa using hw
    exact ⟨by linarith, by linarith⟩
  have hp : IsPreconnected (Metric.sphere (0:ℂ) 2) := isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 2
  obtain ⟨C, hC, h⟩ := chain_cost hm (isCompact_sphere (0:ℂ) 2) hp hz (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨C, hC, fun s w m hs hw hl hf y z hy hz => le_trans (internal_mono (preimage_mono fun v hv => ?_) _ _)
    (h s w m hs hw hl hf y z (by simpa using hy) (by simpa using hz))⟩
  obtain ⟨u, hu, hd⟩ := Metric.mem_thickening_iff.1 hv
  have hu : ‖u‖ = 2 := by simpa using hu
  rw [dist_eq_norm] at hd
  have h1 := norm_le_norm_add_norm_sub' v u
  have h2 := norm_le_norm_add_norm_sub' u v
  rw [norm_sub_rev u v] at h2
  exact ⟨by linarith, by linarith⟩

/-- The offset makes the inner unit as small as we like. -/
theorem offset {ξ : ℝ} (hξ : 0 < ξ) {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, S18.weight ξ m ≤ ε := by
  have h1 : (1/2:ℝ) ^ ξ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hξ
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε h1
  refine ⟨m, le_trans (le_of_eq ?_) hm.le⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  unfold S18.weight
  congr 1
  push_cast; ring

theorem weight_add (ξ : ℝ) (l : ℤ) (m : ℕ) : S18.weight ξ (l + m) = S18.weight ξ l * S18.weight ξ m := by
  unfold S18.weight
  rw [← Real.rpow_add (by norm_num)]
  congr 1
  push_cast; ring

theorem weight_pos (ξ : ℝ) (l : ℤ) : 0 < S18.weight ξ l := Real.rpow_pos_of_pos two_pos _

end CriticalFK.P1877
