import CriticalFK.P114Scale

/-! P114: **labels read from a label**: `label (label x τ) r = label x (τ + r)` for a length measure of the circle.
(The first lemma is the argument of `P166.label_forward`, repeated here so as not to import a later section.) -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace CriticalFK.P114
open S04 P91

variable {ν : Measure ℂ} {s : ℝ} {x : ℂ}

theorem from_add (x : ℂ) (u w : ℝ) : circleFrom (circleFrom x u) w = circleFrom x (u + w) := by
  unfold circleFrom
  rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

theorem label_fwd (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) {τ σ : ℝ}
    (h0 : 0 ≤ τ) (h1 : τ < σ) (h2 : σ < 1) :
    boundaryLabel ν (boundaryLabel ν x τ) (σ - τ) = boundaryLabel ν x σ := by
  have := CircleLength.finite H
  set y := boundaryLabel ν x τ
  set p := boundaryLabel ν x σ
  have hy : y ∈ boundaryCircle := label_mem ν hx τ
  have hp : p ∈ boundaryCircle := label_mem ν hx σ
  set u := turn x y
  set v := turn x p
  have hu := turn_mem x y
  have hv := turn_mem x p
  have hcu : cdf ν s x u = τ := turn_label hs H hx ⟨h0, h1.trans h2⟩
  have hcv : cdf ν s x v = σ := turn_label hs H hx ⟨h0.trans h1.le, h2⟩
  have huv : u < v := by
    by_contra h
    have := cdf_mono (x := x) hs H (not_lt.1 h)
    rw [hcu, hcv] at this; linarith
  have hyu : circleFrom x u = y := circleFrom_turn hx hy
  have hpv : circleFrom y (v - u) = p := by
    rw [← hyu, from_add, add_sub_cancel]; exact circleFrom_turn hx hp
  have harc : initialArc y (v - u) = initialArc x v \ initialArc x u := by
    ext z
    constructor
    · rintro ⟨hz, h⟩
      have hw := turn_mem y z
      have e : circleFrom x (u + turn y z) = z := by
        rw [← from_add, hyu, circleFrom_turn hy hz]
      have h3 : turn x z = u + turn y z := by
        conv_lhs => rw [← e]
        exact turn_circleFrom hx ⟨by linarith [hw.1, hu.1], by linarith [hv.2]⟩
      exact ⟨⟨hz, by rw [h3]; linarith⟩, fun h4 => by
        have := h4.2; rw [h3] at this; linarith [hw.1]⟩
    · rintro ⟨⟨hz, h⟩, h'⟩
      have h3 : u ≤ turn x z := not_lt.1 fun h4 => h' ⟨hz, h4⟩
      have e : circleFrom y (turn x z - u) = z := by
        rw [← hyu, from_add, add_sub_cancel, circleFrom_turn hx hz]
      refine ⟨hz, ?_⟩
      have h4 : turn y z = turn x z - u := by
        conv_lhs => rw [← e]
        exact turn_circleFrom hy ⟨by linarith, by linarith [hu.1, hv.2]⟩
      rw [h4]; linarith
  have hc : cdf ν s y (v - u) = σ - τ := by
    rw [P91.cdf, harc, measure_sdiff (arc_mono x huv.le) (measurableSet_arc x u).nullMeasurableSet
      (measure_ne_top _ _), P91.arc_eq hs H, P91.arc_eq hs H, hcu, hcv,
      ← ENNReal.ofReal_sub _ (mul_nonneg h0 hs.le),
      ENNReal.toReal_ofReal (by nlinarith)]
    field_simp
  rw [← hc, label_cdf hs H hy ⟨by linarith, by linarith [hu.1, hv.2]⟩, hpv]

/-- The way back. -/
theorem label_back (hs : 0 < s) (H : CircleLength ν s) {p : ℂ} (hp : p ∈ boundaryCircle) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    boundaryLabel ν (boundaryLabel ν p u) (1 - u) = p := by
  have := CircleLength.finite H
  set y := boundaryLabel ν p u with hy
  have hy1 : ‖y‖ = 1 := label_mem ν hp u
  have h1 : cdf ν s p (turn p y) = u := turn_label hs H hp ⟨hu.1.le, hu.2⟩
  have hne : p ≠ y := fun k => by
    rw [← k, turn_self hp, cdf_zero] at h1; exact hu.1.ne h1
  obtain ⟨b, hb⟩ := pp_surj hy1 hp hne
  have h2 := P91.arc_eq hs H (pp y b) (turn (pp y b) y)
  rw [arc_back hy1, hb, h1] at h2
  have h3 := high_mass H.1 hy1 b
  rw [h2, H.2.1] at h3
  have h4 : ν (arc y b) = ENNReal.ofReal ((1 - u) * s) := by
    have h5 : ENNReal.ofReal s = ENNReal.ofReal ((1 - u) * s) + ENNReal.ofReal (u * s) := by
      rw [← ENNReal.ofReal_add (mul_nonneg (by linarith [hu.2]) hs.le) (mul_nonneg hu.1.le hs.le)]; congr 1; ring
    rw [h5] at h3
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 h3
  have h6 : cdf ν s y (turn y (pp y b)) = 1 - u := by
    show (ν (arc y b)).toReal / s = _
    rw [h4, ENNReal.toReal_ofReal (mul_nonneg (by linarith [hu.2]) hs.le), mul_div_cancel_right₀ _ hs.ne']
  rw [hb] at h6
  rw [← h6]; exact label_cdf_turn hs H hy1 hp

theorem label_int (ν : Measure ℂ) (x : ℂ) (t : ℝ) (n : ℤ) : boundaryLabel ν x (t + n) = boundaryLabel ν x t := by
  rw [← label_fract ν x (t + n), Int.fract_add_intCast, label_fract]

/-- **Change of the reference point.** -/
theorem label_add (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) (τ r : ℝ) :
    boundaryLabel ν (boundaryLabel ν x τ) r = boundaryLabel ν x (τ + r) := by
  rw [← label_fract ν x τ, ← label_fract ν x (τ + r)]
  have a1 := Int.fract_nonneg τ
  have a2 := Int.fract_lt_one τ
  have b1 := Int.fract_nonneg (τ + r)
  have b2 := Int.fract_lt_one (τ + r)
  have hr : ∃ n : ℤ, r = (Int.fract (τ + r) - Int.fract τ) + n := by
    refine ⟨⌊τ + r⌋ - ⌊τ⌋, ?_⟩
    have := Int.fract_add_floor (τ + r); have := Int.fract_add_floor τ
    push_cast; linarith
  obtain ⟨n, hn⟩ := hr
  rw [show boundaryLabel ν (boundaryLabel ν x (Int.fract τ)) r =
    boundaryLabel ν (boundaryLabel ν x (Int.fract τ)) (Int.fract (τ + r) - Int.fract τ) by conv_lhs => rw [hn, label_int]]
  rcases lt_trichotomy (Int.fract τ) (Int.fract (τ + r)) with k | k | k
  · exact label_fwd hs H hx a1 k b2
  · rw [← k, sub_self, label_zero]
  · have h1 := label_fwd hs H hx b1 k a2
    have h2 := label_back hs H (label_mem ν hx (Int.fract (τ + r))) (u := Int.fract τ - Int.fract (τ + r)) ⟨by linarith, by linarith⟩
    rw [h1] at h2
    rw [← h2, show 1 - (Int.fract τ - Int.fract (τ + r)) = (Int.fract (τ + r) - Int.fract τ) + 1 by ring, label_add_one]

/-- The labels of one side. -/
theorem lab_add (hs : 0 < s) (H : CircleLength ν s) (hx : ‖x‖ = 1) (i : Bool) (q r : ℝ) :
    lab ν (lab ν x s i q) s i r = lab ν x s i (q + r) := by
  unfold lab
  rw [label_add hs H hx]
  congr 1
  cases i <;> simp <;> ring

end CriticalFK.P114
