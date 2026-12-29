import CriticalFK.F14DetachedSource
import CriticalFK.F14RetainedBump
import CriticalFK.F14LowerClock
import CriticalFK.F14GrowthSubsolution

namespace CriticalFK.F14
open Real Filter
open scoped ENNReal Topology

lemma pointed_child_window_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℕ in atTop,
    c ≤ ∑' q, (pointedSpineKernel p q).toReal * childWindow p q := by
  obtain ⟨C, hC, hret⟩ := retained_bump_clock
  let b : ℝ := 1 / (1024 * π ^ 2)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b / (4 * (C + 1)), by positivity, ?_⟩
  filter_upwards [detached_source_lower, logClock_eventually_large (2 * (C + 1)) (by positivity),
    eventually_ge_atTop 32] with p hsource hclock hp
  let L : ℕ := ⌊logClock p / (C + 1)⌋₊
  have hcpos := logClock_pos (show 2 ≤ p by omega)
  have hcut := lower_clock_cutoff hC.le hb.le hclock
  have hL : L ≤ segmentBudget p := by
    exact_mod_cast hcut.1.trans (segmentBudget_clock_lower (show 2 ≤ p by omega))
  let g : ℕ → ℝ≥0∞ := fun q => ENNReal.ofReal (childWindow p q)
  let R : ℕ → ℕ → ℝ := fun t s => (pointedSegmentMoment p t s g).toReal
  have hg (q : ℕ) : g q ≤ 1 := by
    simpa [g] using ENNReal.ofReal_le_ofReal (childWindow_bounds p q).2
  have hR (t s : ℕ) : 0 ≤ R t s ∧ R t s ≤ 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    simpa [R] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      (pointedSegmentMoment_le_one p t s g hg)
  have hzero (s : ℕ) : R 0 s = childWindow p s := by
    dsimp [R, g]
    rw [pointedSegmentMoment_zero, ENNReal.toReal_ofReal (childWindow_bounds p s).1]
  have hstep (t s : ℕ) : R (t + 1) s = if InBand p s ∧ 0 < s then
      (∑' a, (detachedCoefficient s a).toReal * childWindow p a.child) +
        ∑' a, (retainedCoefficient s a).toReal * R t (a.next s)
      else childWindow p s :=
    pointedSegmentMoment_real_succ p t s (childWindow p) (childWindow_bounds p)
  have hout (s : ℕ) (hs : ¬ (InBand p s ∧ 0 < s)) : perimeterBump p s = 0 := by
    apply perimeterBump_zero_outside (by omega : 0 < p)
    intro hh
    exact hs ⟨hh, by have := hh.1; omega⟩
  have hsum (t s : ℕ) (hs : InBand p s ∧ 0 < s) :
      Summable (fun a => (retainedCoefficient s a).toReal * R t (a.next s)) :=
    (coefficient_bounded_test _ (retained_sum_le_one s hs.2) _ (fun a => hR t (a.next s))).1
  have hHsum (s : ℕ) (hs : InBand p s ∧ 0 < s) :
      Summable (fun a => (retainedCoefficient s a).toReal * perimeterBump p (a.next s)) :=
    (coefficient_bounded_test _ (retained_sum_le_one s hs.2) _
      (fun a => ⟨perimeterBump_nonneg _ _, perimeterBump_le_one _ _⟩)).1
  have hlower := stopped_source_lower_bound (fun s => InBand p s ∧ 0 < s)
    (fun s a => (retainedCoefficient s a).toReal) (fun s a => a.next s)
    (fun s => ∑' a, (detachedCoefficient s a).toReal * childWindow p a.child)
    (fun s => perimeterBump p s) (childWindow p) R
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun s => ⟨perimeterBump_nonneg _ _, perimeterBump_le_one _ _⟩)
    (fun s => (childWindow_bounds p s).1) hout hzero hstep hsum hHsum
    (b := b / logClock p) (δ := C / logClock p) (by positivity) (by positivity)
    (fun s hs => hsource s hs.1) (fun s hs => hret p hp s hs.1)
    L hcut.2.1 (segmentBudget p) p
  rw [min_eq_right hL, perimeterBump_center (by omega : 0 < p), mul_one] at hlower
  have hm := hcut.2.2.trans hlower
  have he := coefficient_bounded_test (pointedSpineKernel p)
    (by rw [pointedSpineKernel_sum]) (childWindow p) (childWindow_bounds p)
  rw [he.2.1, pointedSpineKernel_test]
  exact hm

end CriticalFK.F14
