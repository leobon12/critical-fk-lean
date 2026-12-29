import CriticalFK.P1093HitKernel
import CriticalFK.P1022StoppedDefs
import CriticalFK.P38PointRadius

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P38
open S10 P1022 P1093

theorem crossing_iff_stop {a : ℝ} {U : Window} {c : ℝ} {k : Fld U}
    (he : ∃ j, conformalRadius (pointState U c k 0 j).1 0 ≤ a) (j : ℕ) :
    CrossAt a j U c k ↔ radiusStop a U c k = j := by
  simp only [radiusStop, dif_pos he, Nat.find_eq_iff, not_le, CrossAt]

theorem crossing_unique {a : ℝ} {U : Window} {c : ℝ} {k : Fld U} {i j : ℕ}
    (hi : CrossAt a i U c k) (hj : CrossAt a j U c k) : i = j := by
  exact (crossing_iff_stop ⟨i, hi.1⟩ i).1 hi |>.symm.trans
    ((crossing_iff_stop ⟨i, hi.1⟩ j).1 hj)

theorem ae_crossing_exists (h : S43.U6_1a) {a : ℝ} (ha : 0 < a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) (hz : (0 : ℂ) ∈ points U) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∃ j,
      conformalRadius (pointState U c k 0 j).1 0 ≤ a := by
  filter_upwards [ae_pointRadius_tendsto_zero h hU c hz] with k hk
  obtain ⟨j, hj⟩ := (hk.eventually_lt_const ha).exists
  exact ⟨j, hj.le⟩

end CriticalFK.P38
