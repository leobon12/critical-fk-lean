import CriticalFK.P114Shift

/-! Changing the target splits off exactly the arc between the two targets. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P471
open S04 P91

theorem circleFrom_period (x : ℂ) (u : ℝ) : circleFrom x (u + 1) = circleFrom x u := by
  rw [← P114.from_add, circleFrom_one]

theorem turn_forward {x a b : ℂ} (hx : x ∈ boundaryCircle)
    (ha : a ∈ boundaryCircle) (hb : b ∈ boundaryCircle)
    (hab : turn x a ≤ turn x b) :
    turn a b = turn x b - turn x a := by
  have he : circleFrom a (turn x b - turn x a) = b := by
    conv_lhs => arg 1; rw [← circleFrom_turn hx ha]
    rw [P114.from_add, add_sub_cancel, circleFrom_turn hx hb]
  conv_lhs => rw [← he]
  apply turn_circleFrom ha
  exact ⟨sub_nonneg.2 hab, by linarith [(turn_mem x b).2, (turn_mem x a).1]⟩

theorem turn_backward {x a b : ℂ} (hx : x ∈ boundaryCircle)
    (ha : a ∈ boundaryCircle) (hb : b ∈ boundaryCircle)
    (hab : turn x b < turn x a) :
    turn a b = turn x b - turn x a + 1 := by
  have he : circleFrom a (turn x b - turn x a + 1) = b := by
    conv_lhs => arg 1; rw [← circleFrom_turn hx ha]
    rw [P114.from_add,
      show turn x a + (turn x b - turn x a + 1) = turn x b + 1 by ring,
      circleFrom_period, circleFrom_turn hx hb]
  conv_lhs => rw [← he]
  apply turn_circleFrom ha
  exact ⟨by linarith [(turn_mem x b).1, (turn_mem x a).2], by linarith⟩

theorem turn_order_of_avoids {x a b : ℂ} (hx : x ∈ boundaryCircle)
    (ha : a ∈ boundaryCircle) (hb : b ∈ boundaryCircle)
    (hax : a ≠ x) (hbx : b ≠ x) (hab : a ≠ b)
    (havoid : x ∉ initialArc a (turn a b)) : turn x a < turn x b := by
  rcases lt_trichotomy (turn x a) (turn x b) with h | h | h
  · exact h
  · exact False.elim (hab (by
      rw [← circleFrom_turn hx ha, h, circleFrom_turn hx hb]))
  · apply False.elim
    apply havoid
    have ha0 : 0 < turn x a := (P104.turn_pos hx ha hax).1
    have hb0 : 0 < turn x b := (P104.turn_pos hx hb hbx).1
    have h0 : turn x x < turn x a := by rw [P114.turn_self hx]; exact ha0
    refine ⟨hx, ?_⟩
    rw [turn_backward hx ha hx h0, turn_backward hx ha hb h, P114.turn_self hx]
    linarith

theorem initialArc_sdiff {x a b : ℂ} (hx : x ∈ boundaryCircle)
    (ha : a ∈ boundaryCircle) (hb : b ∈ boundaryCircle)
    (hab : turn x a ≤ turn x b) :
    initialArc a (turn a b) =
      initialArc x (turn x b) \ initialArc x (turn x a) := by
  rw [turn_forward hx ha hb hab]
  ext z
  constructor
  · rintro ⟨hz, h⟩
    have hw := turn_mem a z
    have he : circleFrom x (turn x a + turn a z) = z := by
      rw [← P114.from_add, circleFrom_turn hx ha, circleFrom_turn ha hz]
    have hturn : turn x z = turn x a + turn a z := by
      conv_lhs => rw [← he]
      exact turn_circleFrom hx ⟨by linarith [hw.1, (turn_mem x a).1], by linarith [(turn_mem x b).2]⟩
    refine ⟨⟨hz, by rw [hturn]; linarith⟩, fun h' => ?_⟩
    have := h'.2
    rw [hturn] at this
    linarith [hw.1]
  · rintro ⟨⟨hz, h⟩, h'⟩
    have hge : turn x a ≤ turn x z := not_lt.1 fun hlt => h' ⟨hz, hlt⟩
    exact ⟨hz, by rw [turn_forward hx ha hz hge]; linarith⟩

/-- The change in the first side length is the boundary mass between targets. -/
theorem arcMeasure_add {ν : Measure ℂ} [IsFiniteMeasure ν] {x a b : ℂ}
    (hx : x ∈ boundaryCircle) (ha : a ∈ boundaryCircle) (hb : b ∈ boundaryCircle)
    (hax : a ≠ x) (hbx : b ≠ x) (hab : a ≠ b)
    (havoid : x ∉ initialArc a (turn a b)) :
    (arcMeasure ν x b univ).toReal =
      (arcMeasure ν x a univ).toReal + (arcMeasure ν a b univ).toReal := by
  have ho := turn_order_of_avoids hx ha hb hax hbx hab havoid
  have he := initialArc_sdiff hx ha hb ho.le
  simp only [arcMeasure, Measure.restrict_apply_univ]
  rw [he]
  have hm := measure_add_sdiff (μ := ν) (measurableSet_arc x (turn x a)).nullMeasurableSet
    (initialArc x (turn x b))
  rw [union_eq_right.2 (arc_mono x ho.le)] at hm
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact congrArg ENNReal.toReal hm.symm

#print axioms arcMeasure_add
end CriticalFK.P471
