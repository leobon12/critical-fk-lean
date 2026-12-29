import CriticalFK.F14DiskProofs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

namespace CriticalFK.F14
open scoped ENNReal

private def stick : ℕ → DiskCode
  | 0 => .point
  | n + 1 => .bridge .point (stick n)

private theorem stick_perimeter (n : ℕ) : (stick n).perimeter = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stick, DiskCode.perimeter, ih, Nat.mul_add]

private theorem stick_wf (n : ℕ) : (stick n).WellFormed := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨trivial, ih⟩

private theorem zero_perimeter (d : DiskCode) (hd : d.WellFormed)
    (h : d.perimeter = 0) : d = .point := by
  cases d with
  | point => rfl
  | bridge a b => simp [DiskCode.perimeter] at h
  | ring p side runs inner outer =>
    have hp := hd.1
    simp only [DiskCode.perimeter] at h
    omega

theorem witness (p : ℕ) :
    ∃ d : DiskCode, d.WellFormed ∧ d.perimeter = p := by
  cases p with
  | zero => exact ⟨.point, trivial, rfl⟩
  | succ n =>
    refine ⟨.ring (n + 1) .left (List.replicate (n + 1) 0) .point (stick n), ?_, rfl⟩
    simp only [DiskCode.WellFormed, List.length_replicate, List.sum_replicate,
      smul_zero, DiskCode.perimeter, stick_perimeter]
    exact ⟨by omega, by omega, trivial, by omega, trivial, stick_wf n⟩

theorem partition_positive (p : ℕ) : 0 < partition p := by
  obtain ⟨d, hd, hper⟩ := witness p
  have hx : 0 < criticalX := by unfold criticalX; positivity
  have hw : 0 < diskWeight d := by
    rw [diskWeight, if_pos hd]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hx)))
  exact hw.trans_le (by simpa [hper, partition] using
    (ENNReal.le_tsum (f := fun e : DiskCode =>
      if e.perimeter = p then diskWeight e else 0) d))

theorem mean_volume_zero : diskMeanVolume 0 = 0 := by
  apply ENNReal.tsum_eq_zero.mpr
  intro d
  by_cases hw : d.WellFormed
  · by_cases hp : d.perimeter = 0
    · have he := zero_perimeter d hw hp
      subst d
      simp [DiskCode.volume]
    · simp [diskMass, hp]
  · simp [diskMass, diskWeight, hw]

theorem expected_unexamined_volume_le (p t : ℕ) :
    (∑' d : DiskCode, diskMass p d *
      (((runSegment p t d).fillings.map DiskCode.volume).sum : ℝ≥0∞)) ≤
    diskMeanVolume p := by
  apply ENNReal.tsum_le_tsum
  intro d
  have hv := segment_volume p t d
  have hle : ((runSegment p t d).fillings.map DiskCode.volume).sum ≤ d.volume := by omega
  gcongr

private theorem filling_weight (ds : List DiskCode)
    (hf : ∀ d ∈ ds, d.WellFormed) :
    (ds.map diskWeight).prod =
      ENNReal.ofReal criticalX ^ (ds.map DiskCode.volume).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd := hf d (by simp)
    have hds := ih (fun e he => hf e (by simp [he]))
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    rw [hds, diskWeight, if_pos hd]

theorem segment_weight_factorization (p t : ℕ) (d : DiskCode) (hd : d.WellFormed) :
    diskWeight d = ENNReal.ofReal criticalX ^ (runSegment p t d).exposed *
      ((runSegment p t d).fillings.map diskWeight).prod := by
  rw [filling_weight _ (run_segment_fillings p t d hd)]
  rw [diskWeight, if_pos hd, ← segment_volume p t d, pow_add, mul_comm]

end CriticalFK.F14
