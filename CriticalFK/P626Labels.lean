import CriticalFK.P613Labels

/-! Fractional length labels for a boundary map that reverses orientation. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal

namespace CriticalFK.P626
open S04

theorem label_zero {ν : Measure ℂ} {s : ℝ} (hs : 0 < s)
    (H : CircleLength ν s) : boundaryLabel ν 1 0 = 1 := by
  have h1 : (1 : ℂ) ∈ boundaryCircle := norm_one
  simpa only [P91.cdf_zero, P91.circleFrom_zero] using
    P91.label_cdf hs H h1 (show (0 : ℝ) ∈ Icc 0 1 by simp)

/-- The root is omitted in the order condition because reversal fixes the root
but reverses the linear order on the remainder of the circle. -/
theorem label_reverse {ν ν' : Measure ℂ} {s : ℝ} {f : ℂ → ℂ}
    (hs : 0 < s) (H : CircleLength ν s) (H' : CircleLength ν' s)
    (hc : ContinuousOn f boundaryCircle) (hm : MapsTo f boundaryCircle boundaryCircle)
    (hf : ν.map f = ν') (hr : f 1 = 1)
    (ho : ∀ z ∈ boundaryCircle, z ≠ 1 → ∀ w ∈ boundaryCircle, w ≠ 1 →
      (turn 1 (f z) < turn 1 (f w) ↔ turn 1 w < turn 1 z))
    (t : ℝ) : f (boundaryLabel ν 1 t) = boundaryLabel ν' 1 (-t) := by
  letI : IsFiniteMeasure ν := P91.CircleLength.finite H
  have h1 : (1 : ℂ) ∈ boundaryCircle := norm_one
  have ht : Int.fract t ∈ Ico (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  by_cases ht0 : Int.fract t = 0
  · rw [← P91.label_fract ν 1 t, ht0, label_zero hs H, hr,
      ← P91.label_fract ν' 1 (-t), Int.fract_neg_eq_zero.2 ht0, label_zero hs H']
  let y := boundaryLabel ν 1 (Int.fract t)
  have hy : y ∈ boundaryCircle := P91.label_mem ν h1 _
  have hty : P91.cdf ν s 1 (turn 1 y) = Int.fract t :=
    P91.turn_label hs H h1 ht
  have hy1 : y ≠ 1 := by
    intro he
    have ht11 : turn 1 1 = 0 := by simp [turn]
    rw [he, ht11, P91.cdf_zero] at hty
    exact ht0 hty.symm
  have hmass : ν' (initialArc 1 (turn 1 (f y))) =
      ν (initialArc 1 (turn 1 y))ᶜ := by
    rw [← hf, Measure.map_apply_of_aemeasurable (P613.circle_aemeasurable H.1 hc)
      (P91.measurableSet_arc _ _)]
    have hcircle : ∀ᵐ z ∂ν, z ∈ boundaryCircle := by
      rw [ae_iff]; exact H.1
    have hn1 : ∀ᵐ z ∂ν, z ∉ ({1} : Set ℂ) := by
      rw [ae_iff]; simpa using H.2.2.1 1
    have hny : ∀ᵐ z ∂ν, z ∉ ({y} : Set ℂ) := by
      rw [ae_iff]; simpa using H.2.2.1 y
    apply measure_congr
    apply Filter.eventuallyEqSet_iff.2
    filter_upwards [hcircle, hn1, hny] with z hz hz1 hzy
    have hne : turn 1 z ≠ turn 1 y := by
      intro he
      apply hzy
      change z = y
      rw [← P91.circleFrom_turn h1 hz, ← P91.circleFrom_turn h1 hy, he]
    change (f z ∈ boundaryCircle ∧ turn 1 (f z) < turn 1 (f y)) ↔
      ¬ (z ∈ boundaryCircle ∧ turn 1 z < turn 1 y)
    rw [and_iff_right (hm hz), and_iff_right hz, ho z hz hz1 y hy hy1]
    exact ⟨fun h => not_lt.2 h.le, fun h => lt_of_le_of_ne (not_lt.1 h) hne.symm⟩
  have hsum : (ν (initialArc 1 (turn 1 y))).toReal +
      (ν' (initialArc 1 (turn 1 (f y)))).toReal = s := by
    rw [hmass, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl (P91.measurableSet_arc _ _), H.2.1,
      ENNReal.toReal_ofReal hs.le]
  have hcdf : P91.cdf ν' s 1 (turn 1 (f y)) = 1 - Int.fract t := by
    have hdiv := congrArg (fun v : ℝ => v / s) hsum
    rw [add_div, div_self hs.ne'] at hdiv
    change P91.cdf ν s 1 (turn 1 y) + P91.cdf ν' s 1 (turn 1 (f y)) = 1 at hdiv
    rw [hty] at hdiv
    linarith
  have hl := P91.label_cdf_turn hs H' h1 (hm hy)
  rw [hcdf, ← Int.fract_neg ht0, P91.label_fract] at hl
  simpa only [y, P91.label_fract] using hl.symm

end CriticalFK.P626

#print axioms CriticalFK.P626.label_reverse
