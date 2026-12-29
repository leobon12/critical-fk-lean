import CriticalFK.P114Lines

/-! P114: **the labels of a side as a decreasing function** of the coordinate in the half-plane. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open S04 (boundaryCircle CircleLength initialArc turn circleFrom boundaryLabel)
open P112 (Marks)
open P106 (Gen drv)

variable {γ : ℝ} {d : MarkedD} {g : Geometry}

/-- The arc from `x` to `t` is the set of the points which are seen from `t` not before `x`. -/
theorem arc_back {t : ℂ} (ht : ‖t‖ = 1) (b : ℝ) : initialArc (pp t b) (turn (pp t b) t) = pp t '' Ici b := by
  have hx : ‖pp t b‖ = 1 := pp_norm ht b
  have ha := P104.turn_pos ht hx (pp_ne ht b)
  set α := turn t (pp t b) with hα
  have ex : pp t b = circleFrom t α := (P91.circleFrom_turn (x := t) (z := pp t b) ht hx).symm
  have shift : ∀ u v : ℝ, circleFrom (circleFrom t u) v = circleFrom t (u + v) := fun u v => by
    unfold S04.circleFrom; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have per : ∀ u : ℝ, circleFrom t (u + 1) = circleFrom t u := fun u => by
    unfold S04.circleFrom
    rw [show ((2 * Real.pi * (u + 1) : ℝ) : ℂ) * Complex.I = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have key : ∀ β ∈ Ico (0 : ℝ) 1, turn (pp t b) (circleFrom t β) = if α ≤ β then β - α else β - α + 1 := fun β hβ => by
    split_ifs with k
    · have h1 := P91.turn_circleFrom (x := pp t b) hx (u := β - α) ⟨sub_nonneg.2 k, by linarith [hβ.2, ha.1]⟩
      rwa [ex, shift, add_sub_cancel, ← ex] at h1
    · have h1 := P91.turn_circleFrom (x := pp t b) hx (u := β - α + 1) ⟨by linarith [hβ.1, ha.2], by linarith [not_le.1 k]⟩
      rwa [ex, shift, show α + (β - α + 1) = β + 1 by ring, per, ← ex] at h1
  have e0 : turn (pp t b) t = 1 - α := by
    have h1 := key 0 ⟨le_rfl, one_pos⟩
    rw [if_neg (not_le.2 ha.1), P91.circleFrom_zero] at h1
    rw [h1]; ring
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    have hz : ‖z‖ = 1 := h1
    have hzt : z ≠ t := fun k => by rw [k] at h2; exact lt_irrefl _ h2
    obtain ⟨x, rfl⟩ := pp_surj ht hz hzt
    refine ⟨x, mem_Ici.2 (not_lt.1 fun k => ?_), rfl⟩
    have h3 := (turn_lt ht).2 k
    have h4 := key _ (P91.turn_mem t (pp t x))
    rw [if_neg (not_le.2 h3), P91.circleFrom_turn (x := t) (z := pp t x) ht hz] at h4
    rw [h4, e0] at h2
    linarith [(P91.turn_mem t (pp t x)).1]
  · rintro ⟨x, hxb, rfl⟩
    have hz := pp_norm ht x
    refine ⟨hz, ?_⟩
    have h3 : α ≤ turn t (pp t x) := not_lt.1 fun k => not_lt.2 hxb ((turn_lt ht).1 k)
    have h4 := key _ (P91.turn_mem t (pp t x))
    rw [if_pos h3, P91.circleFrom_turn (x := t) (z := pp t x) ht hz] at h4
    rw [h4, e0]; linarith [(P91.turn_mem t (pp t x)).2]

/-- The two side lengths read as arcs from the target. -/
theorem split_true (hd : Marks d) (hg : Gen g) {s : ℝ≥0} {a b : ℝ} (hA : Aff d g s a b)
    (hC : CircleLength (stateAt γ d g s).boundary (mass (stateAt γ d g s))) :
    sideValue (splitAt γ d g s) false = ((stateAt γ d g s).boundary (pp (tgt d g s) '' Ici b)).toReal ∧
    sideValue (splitAt γ d g s) true = ((stateAt γ d g s).boundary (arc (tgt d g s) b)).toReal := by
  have ht := (tgt_spec hd hg.tame hg.full0 s).1
  have h1 : S04.arcMeasure (stateAt γ d g s).boundary (stateAt γ d g s).source (stateAt γ d g s).target univ =
      (stateAt γ d g s).boundary (pp (tgt d g s) '' Ici b) := by
    unfold S04.arcMeasure
    rw [Measure.restrict_apply_univ, tip_eq hd hg hA]
    show (stateAt γ d g s).boundary (initialArc _ (turn _ (tgt d g s))) = _
    rw [arc_back ht]
  have h2 := high_mass hC.1 ht b
  refine ⟨by show (S04.arcMeasure _ _ _ univ).toReal = _; rw [h1], ?_⟩
  show ((stateAt γ d g s).boundary univ).toReal - (S04.arcMeasure _ _ _ univ).toReal = _
  rw [h1, ← h2, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), add_sub_cancel_right]

/-- **The coordinate of a label.** -/
structure Scale (γ : ℝ) (d : MarkedD) (g : Geometry) (s : ℝ≥0) (a b : ℝ) (i : Bool) (W : ℝ → ℝ) : Prop where
  pos : ∀ q ∈ Ioo 0 (sideValue (splitAt γ d g s) i), 0 < W q
  eq : ∀ q ∈ Ioo 0 (sideValue (splitAt γ d g s) i), (stateAt γ d g s).prime i q = pp (tgt d g s) (a * (sg i * W q) + b)
  anti : ∀ q ∈ Ioo 0 (sideValue (splitAt γ d g s) i), ∀ q' ∈ Ioo 0 (sideValue (splitAt γ d g s) i), q < q' → W q' < W q
  onto : ∀ w > 0, ∃ q ∈ Ioo 0 (sideValue (splitAt γ d g s) i), W q = w

theorem exists_scale (hd : Marks d) (hg : Gen g) {s : ℝ≥0} {a b : ℝ} (hA : Aff d g s a b) (hm : 0 < mass (stateAt γ d g s))
    (hC : CircleLength (stateAt γ d g s).boundary (mass (stateAt γ d g s))) (i : Bool) : ∃ W, Scale γ d g s a b i W := by
  have ht := (tgt_spec hd hg.tame hg.full0 s).1
  obtain ⟨e1, e2⟩ := split_true hd hg hA hC
  set ν := (stateAt γ d g s).boundary with hν
  set t := tgt d g s with htd
  have ha := hA.pos
  have fin : ∀ S, ν S ≠ ⊤ := fun S => measure_ne_top _ _
  have hν1 : ∀ S, ν S ≤ ENNReal.ofReal (mass (stateAt γ d g s)) := fun S =>
    (measure_mono (subset_univ S)).trans (ENNReal.ofReal_toReal (fin univ)).ge
  cases i
  · -- the counterclockwise side: `Ici`
    set L := sideValue (splitAt γ d g s) false with hL
    have hLm : L ≤ mass (stateAt γ d g s) := by rw [e1]; exact ENNReal.toReal_mono (fin _) (measure_mono (subset_univ _))
    have h1 : ∀ q ∈ Ioo 0 L, ∃ w, (stateAt γ d g s).prime false q = pp t (a * w + b) ∧ ν (pp t '' Ici (a * w + b)) = ENNReal.ofReal q := fun q hq => by
      obtain ⟨x, k1, k2⟩ := exists_high hm hC ht hq.1 (hq.2.trans_le hLm)
      refine ⟨(x - b) / a, ?_, ?_⟩ <;> rw [mul_div_cancel₀ _ ha.ne', sub_add_cancel]
      · rw [prime_eq]; simpa [lab] using k1
      · exact k2
    choose! W hW1 hW2 using h1
    have hlt : ∀ {x y : ℝ}, ν (pp t '' Ici x) < ν (pp t '' Ici y) → y < x := fun {x y} k => by
      by_contra k'; exact absurd k (not_lt.2 (measure_mono (image_mono (Ici_subset_Ici.2 (not_lt.1 k')))))
    have hb : ν (pp t '' Ici b) = ENNReal.ofReal L := by rw [e1, ENNReal.ofReal_toReal (fin _)]
    have cancel : ∀ {x y : ℝ}, a * x + b < a * y + b → x < y := fun {x y} k =>
      lt_of_mul_lt_mul_left (show a * x < a * y by linarith) ha.le
    refine ⟨W, fun q hq => ?_, fun q hq => by rw [hW1 q hq]; simp [sg, htd], fun q hq q' hq' hqq => ?_, fun w hw => ?_⟩
    · have : b < a * W q + b := hlt (by rw [hW2 q hq, hb]; exact (ENNReal.ofReal_lt_ofReal_iff (hq.1.trans hq.2)).2 hq.2)
      exact cancel (by rw [mul_zero, zero_add]; exact this)
    · exact cancel (hlt (by rw [hW2 q hq, hW2 q' hq']; exact (ENNReal.ofReal_lt_ofReal_iff hq'.1).2 hqq))
    · have h2 : (ν (pp t '' Ici (a * w + b))).toReal ∈ Ioo 0 L := by
        constructor
        · exact ENNReal.toReal_pos (zero_le.trans_lt (high_lt hm hC ht (lt_add_one (a * w + b)))).ne' (fin _)
        · rw [e1]; exact (ENNReal.toReal_lt_toReal (fin _) (fin _)).2 (high_lt hm hC ht (by nlinarith))
      refine ⟨_, h2, ?_⟩
      have h3 := hW2 _ h2
      rw [ENNReal.ofReal_toReal (fin _)] at h3
      by_contra k
      rcases lt_or_gt_of_ne k with k | k
      · exact absurd h3 (high_lt hm hC ht (by nlinarith)).ne'
      · exact absurd h3 (high_lt hm hC ht (by nlinarith)).ne
  · set L := sideValue (splitAt γ d g s) true with hL
    have hLm : L ≤ mass (stateAt γ d g s) := by rw [e2]; exact ENNReal.toReal_mono (fin _) (measure_mono (subset_univ _))
    have h1 : ∀ q ∈ Ioo 0 L, ∃ w, (stateAt γ d g s).prime true q = pp t (a * (-w) + b) ∧ ν (arc t (a * (-w) + b)) = ENNReal.ofReal q := fun q hq => by
      obtain ⟨x, k1, k2⟩ := exists_low hm hC ht hq.1 (hq.2.trans_le hLm)
      refine ⟨-((x - b) / a), ?_, ?_⟩ <;> rw [neg_neg, mul_div_cancel₀ _ ha.ne', sub_add_cancel]
      · rw [prime_eq]; simpa [lab] using k1
      · exact k2
    choose! W hW1 hW2 using h1
    have hlt : ∀ {x y : ℝ}, ν (arc t x) < ν (arc t y) → x < y := fun {x y} k => by
      by_contra k'
      rcases (not_lt.1 k').eq_or_lt with k' | k'
      · rw [k'] at k; exact lt_irrefl _ k
      · exact lt_asymm k (arc_lt hm hC ht k')
    have hb : ν (arc t b) = ENNReal.ofReal L := by rw [e2, ENNReal.ofReal_toReal (fin _)]
    have cancel : ∀ {x y : ℝ}, a * x + b < a * y + b → x < y := fun {x y} k =>
      lt_of_mul_lt_mul_left (show a * x < a * y by linarith) ha.le
    refine ⟨W, fun q hq => ?_, fun q hq => by rw [hW1 q hq]; simp [sg, htd], fun q hq q' hq' hqq => ?_, fun w hw => ?_⟩
    · have : a * (-W q) + b < b := hlt (by rw [hW2 q hq, hb]; exact (ENNReal.ofReal_lt_ofReal_iff (hq.1.trans hq.2)).2 hq.2)
      have := cancel (x := -W q) (y := 0) (by rw [mul_zero, zero_add]; exact this)
      linarith
    · have := cancel (x := -W q) (y := -W q') (hlt (by rw [hW2 q hq, hW2 q' hq']; exact (ENNReal.ofReal_lt_ofReal_iff hq'.1).2 hqq))
      linarith
    · have h2 : (ν (arc t (a * (-w) + b))).toReal ∈ Ioo 0 L := by
        constructor
        · exact ENNReal.toReal_pos (zero_le.trans_lt (arc_lt hm hC ht (sub_one_lt (a * (-w) + b)))).ne' (fin _)
        · rw [e2]; exact (ENNReal.toReal_lt_toReal (fin _) (fin _)).2 (arc_lt hm hC ht (by nlinarith))
      refine ⟨_, h2, ?_⟩
      have h3 := hW2 _ h2
      rw [ENNReal.ofReal_toReal (fin _)] at h3
      by_contra k
      rcases lt_or_gt_of_ne k with k | k
      · exact absurd h3 (arc_lt hm hC ht (by nlinarith)).ne'
      · exact absurd h3 (arc_lt hm hC ht (by nlinarith)).ne

end CriticalFK.P114
