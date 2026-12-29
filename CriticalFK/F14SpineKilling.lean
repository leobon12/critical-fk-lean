import CriticalFK.F14TotalNormalization

namespace CriticalFK.F14
open scoped ENNReal

theorem exposedMeanVolume_positive (p : ℕ) (hp : 0 < p) :
    0 < exposedMeanVolume p := by
  obtain ⟨d, hd, hdp⟩ := witness p
  let e := DiskCode.ring p .left [0, 0] .point d
  have he : e.WellFormed := by
    simp [e, DiskCode.WellFormed, DiskCode.perimeter, hp, hd, hdp]
  have hmass : 0 < diskMass p e := by
    apply pos_iff_ne_zero.mpr
    simp only [diskMass, e, DiskCode.perimeter, ite_true, ne_eq,
      ENNReal.div_eq_zero_iff, not_or]
    constructor
    · rw [diskWeight, if_pos he]
      exact pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr criticalX_pos))
    · exact ne_of_lt (partition_finite p)
  have hext : 0 < (runSegment p (segmentBudget p) e).exposed := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (segmentBudget_pos p))
    have hband : InBand p e.perimeter ∧ e ≠ .point := by
      simp [e, DiskCode.perimeter, InBand]
      omega
    rw [hn, runSegment, if_pos hband]
    simp [SegmentOutput.prepend, e, DiskCode.localVolume]
  have hterm : 0 < diskMass p e * (runSegment p (segmentBudget p) e).exposed :=
    pos_iff_ne_zero.mpr (mul_ne_zero hmass.ne' (by exact_mod_cast hext.ne'))
  exact hterm.trans_le (ENNReal.le_tsum (f := fun a : DiskCode =>
    diskMass p a * (runSegment p (segmentBudget p) a).exposed) e)

theorem exposedMeanVolume_finite (p : ℕ) : exposedMeanVolume p < ⊤ := by
  by_cases hp : p = 0
  · subst p
    simp only [exposedMeanVolume, diskMass_zero]
    rw [tsum_eq_single DiskCode.point]
    · have he (n : ℕ) : (runSegment 0 n .point).exposed = 0 := by
        cases n <;> simp [runSegment]
      simp [he]
    · intro d hd; simp [hd]
  · have hb := expected_volume_balance p (Nat.pos_of_ne_zero hp)
    exact lt_of_le_of_lt (by rw [← hb]; exact le_add_left le_rfl) (mean_volume_finite p)

/-- Every positive perimeter has strictly positive killing in one balanced
segment, because a two-triangle ring can be exposed at its first step. -/
theorem spine_mass_lt_one (p : ℕ) (hp : 0 < p) : (∑' q, spineKernel p q) < 1 := by
  have he := spine_mass_exposure_balance p hp (ne_of_gt (mean_volume_positive p hp))
    (ne_of_lt (mean_volume_finite p))
  have hpos : 0 < exposedMeanVolume p / diskMeanVolume p :=
    ENNReal.div_pos (ne_of_gt (exposedMeanVolume_positive p hp)) (ne_of_lt (mean_volume_finite p))
  have hf : (∑' q, spineKernel p q) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (spine_substochastic p)
  calc
    _ < (∑' q, spineKernel p q) + exposedMeanVolume p / diskMeanVolume p :=
      ENNReal.lt_add_right hf hpos.ne'
    _ = 1 := he

/-- Killing is uniform on each finite set of positive perimeters. -/
theorem spine_mass_uniform_finite (N : ℕ) :
    ∃ c : ℝ≥0∞, c < 1 ∧ ∀ p : ℕ, 0 < p → p ≤ N →
      (∑' q, spineKernel p q) ≤ c := by
  induction N with
  | zero =>
    refine ⟨0, by norm_num, ?_⟩
    intro p hp hN
    omega
  | succ N ih =>
    obtain ⟨c, hc, hb⟩ := ih
    refine ⟨max c (∑' q, spineKernel (N + 1) q),
      max_lt hc (spine_mass_lt_one _ (by omega)), ?_⟩
    intro p hp hN
    by_cases h : p ≤ N
    · exact (hb p hp h).trans (le_max_left _ _)
    · have he : p = N + 1 := by omega
      rw [he]
      exact le_max_right _ _

end CriticalFK.F14
