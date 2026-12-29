import CriticalFK.P91Length
import IGBlueprint.Lib.N25_1PlaneMarkov

/-! P468: changing the origin of boundary length coordinates. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical

namespace CriticalFK.P468
open S04 P91

theorem turn_change {a x y : ℂ} (ha : a ∈ boundaryCircle)
    (hx : x ∈ boundaryCircle) (hy : y ∈ boundaryCircle) :
    turn x y = if turn a x ≤ turn a y then turn a y - turn a x
      else turn a y - turn a x + 1 := by
  have hax := turn_mem a x
  have hay := turn_mem a y
  have key : ∀ t : ℝ, circleFrom x t = circleFrom a (turn a x + t) := by
    intro t
    conv_lhs => rw [← circleFrom_turn ha hx]
    unfold circleFrom
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have per : ∀ t : ℝ, circleFrom a (t + 1) = circleFrom a t := by
    intro t
    unfold circleFrom
    have he : ((2 * Real.pi * (t + 1) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [he, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  split_ifs with h
  · have he : circleFrom x (turn a y - turn a x) = y := by
      rw [key, add_sub_cancel, circleFrom_turn ha hy]
    conv_lhs => rw [← he]
    exact turn_circleFrom hx ⟨sub_nonneg.2 h, by linarith [hax.1, hay.2]⟩
  · have he : circleFrom x (turn a y - turn a x + 1) = y := by
      rw [key, show turn a x + (turn a y - turn a x + 1) = turn a y + 1 by ring,
        per, circleFrom_turn ha hy]
    conv_lhs => rw [← he]
    exact turn_circleFrom hx ⟨by linarith [hax.2, hay.1], by linarith⟩

theorem arc_change {a x y : ℂ} (ha : a ∈ boundaryCircle)
    (hx : x ∈ boundaryCircle) (hy : y ∈ boundaryCircle) :
    initialArc x (turn x y) =
      if turn a x ≤ turn a y then initialArc a (turn a y) \ initialArc a (turn a x)
      else boundaryCircle \ (initialArc a (turn a x) \ initialArc a (turn a y)) := by
  ext z
  by_cases hz : z ∈ boundaryCircle
  · have hax := turn_mem a x
    have hay := turn_mem a y
    have haz := turn_mem a z
    simp only [initialArc, mem_ofPred_eq, hz, true_and,
      turn_change ha hx hy, turn_change ha hx hz]
    split_ifs <;> simp only [mem_ofPred_eq, Set.mem_sdiff, hz, true_and, not_lt] <;>
      grind
  · split_ifs <;> simp [initialArc, hz]

theorem coord_mem {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (hν : CircleLength ν s)
    {a : ℂ} (ha : a ∈ boundaryCircle) (x : ℂ) : lengthTurn ν a x ∈ Ico (0 : ℝ) 1 := by
  rw [coord_eq hs hν]
  have ht := turn_mem a x
  refine ⟨(cdf_mem hs hν ⟨ht.1, ht.2.le⟩).1, ?_⟩
  have h := cdf_strict hs hν ha ⟨ht.1, ht.2.le⟩ (show (1 : ℝ) ∈ Icc 0 1 by simp) ht.2
  rwa [cdf_one hs hν] at h

theorem coord_change {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (hν : CircleLength ν s)
    {a x y : ℂ} (ha : a ∈ boundaryCircle) (hx : x ∈ boundaryCircle)
    (hy : y ∈ boundaryCircle) :
    lengthTurn ν x y = Int.fract (lengthTurn ν a y - lengthTurn ν a x) := by
  have := CircleLength.finite hν
  have hx' := coord_mem hs hν ha x
  have hy' := coord_mem hs hν ha y
  have hax := turn_mem a x
  have hay := turn_mem a y
  have hord : lengthTurn ν a x ≤ lengthTurn ν a y ↔ turn a x ≤ turn a y := by
    rw [coord_eq hs hν, coord_eq hs hν]
    exact (cdf_strict hs hν ha).le_iff_le ⟨hax.1, hax.2.le⟩ ⟨hay.1, hay.2.le⟩
  have hmass : ∀ z, (ν (initialArc a (turn a z))).toReal = lengthTurn ν a z * s := by
    intro z
    rw [coord_eq hs hν, cdf, div_mul_cancel₀ _ hs.ne']
  rw [coord_eq hs hν, cdf, arc_change ha hx hy]
  split_ifs with h
  · rw [measure_sdiff (arc_mono a h) (measurableSet_arc _ _).nullMeasurableSet (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono (arc_mono a h)) (measure_ne_top _ _),
      hmass, hmass, ← sub_mul, mul_div_cancel_right₀ _ hs.ne',
      Int.fract_eq_self.2 ⟨sub_nonneg.2 (hord.2 h), by linarith [hx'.1, hy'.2]⟩]
  · have hlt : turn a y < turn a x := lt_of_not_ge h
    have hsub : initialArc a (turn a x) \ initialArc a (turn a y) ⊆ boundaryCircle :=
      fun _ hz => hz.1.1
    rw [measure_sdiff hsub ((measurableSet_arc _ _).diff (measurableSet_arc _ _)).nullMeasurableSet
        (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _), circle_mass hν,
      ENNReal.toReal_ofReal hs.le,
      measure_sdiff (arc_mono a hlt.le) (measurableSet_arc _ _).nullMeasurableSet (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono (arc_mono a hlt.le)) (measure_ne_top _ _), hmass, hmass]
    have hfr : Int.fract (lengthTurn ν a y - lengthTurn ν a x) =
        lengthTurn ν a y - lengthTurn ν a x + 1 := by
      rw [← Int.fract_add_one, Int.fract_eq_self.2
        ⟨by linarith [hy'.1, hx'.2], by have := not_le.2 hlt; rw [← hord] at this; linarith⟩]
    rw [hfr]
    field_simp
    ring

theorem coord_label {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (hν : CircleLength ν s)
    {a : ℂ} (ha : a ∈ boundaryCircle) (t : ℝ) :
    lengthTurn ν a (boundaryLabel ν a t) = Int.fract t := by
  rw [← label_fract ν a t, coord_eq hs hν]
  exact turn_label hs hν ha ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩

theorem label_coord {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (hν : CircleLength ν s)
    {a x : ℂ} (ha : a ∈ boundaryCircle) (hx : x ∈ boundaryCircle) :
    boundaryLabel ν a (lengthTurn ν a x) = x := by
  rw [coord_eq hs hν]
  exact label_cdf_turn hs hν ha hx

theorem label_add {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (hν : CircleLength ν s)
    {a : ℂ} (ha : a ∈ boundaryCircle) (u t : ℝ) :
    boundaryLabel ν (boundaryLabel ν a u) t = boundaryLabel ν a (u + t) := by
  have hx := label_mem ν ha u
  have hy := label_mem ν ha (u + t)
  have he := label_coord hs hν hx hy
  rw [coord_change hs hν ha hx hy, coord_label hs hν ha,
    coord_label hs hν ha, Int.fract_fract_sub_fract,
    add_sub_cancel_left, label_fract] at he
  exact he

theorem measurable_label_root (ν : Measure ℂ) [IsFiniteMeasure ν] (t : ℝ) :
    Measurable (fun x : ℂ => boundaryLabel ν x t) := by
  let v : FiniteMeasure ℂ := ⟨ν, inferInstance⟩
  have hm : Measurable (fun x : ℂ => (v, x, t)) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  exact measurable_label.comp hm

theorem map_label_root {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (hν : CircleLength ν s)
    (t : ℝ) : (lengthProbability ν).map (fun x => boundaryLabel ν x t) =
      lengthProbability ν := by
  have := CircleLength.finite hν
  have ha : (1 : ℂ) ∈ boundaryCircle := by simp [boundaryCircle]
  have hm := (label_cont hs hν ha).measurable
  rw [← map_label hs hν ha, Measure.map_map (measurable_label_root ν t) hm]
  have he : (fun x => boundaryLabel ν x t) ∘ boundaryLabel ν 1 =
      boundaryLabel ν 1 ∘ (fun u => Int.fract (t + u)) := by
    funext u
    simp only [Function.comp_apply, label_add hs hν ha, label_fract, add_comm u t]
  have hmshift : Measurable (fun u : ℝ => Int.fract (t + u)) :=
    measurable_fract.comp (measurable_const.add measurable_id)
  rw [he, ← Measure.map_map hm hmshift]
  have hshift : (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u => Int.fract (t + u)) =
      volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc,
      IGBlueprint.Lib.N25_1.map_fract_add_Icc,
      Measure.restrict_congr_set Ico_ae_eq_Icc]
  rw [hshift]

end CriticalFK.P468

#print axioms CriticalFK.P468.coord_change
#print axioms CriticalFK.P468.map_label_root
