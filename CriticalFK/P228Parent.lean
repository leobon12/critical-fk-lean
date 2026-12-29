import CriticalFK.P91Circle
import CriticalFK.S07DefsCanonical

/-! U6.birthAttachments, geometry: the two original arcs of the parent circle, read from
the target by their heights. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P228
open S04 S07 P91

/-- The target is at length τ from the source; then the source is at length 1 - τ from
the target. -/
theorem label_back {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (H : CircleLength ν s) {x : ℂ}
    (hx : x ∈ boundaryCircle) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    boundaryLabel ν (boundaryLabel ν x τ) (1 - τ) = x := by
  have := CircleLength.finite H
  set y := boundaryLabel ν x τ
  have hy : y ∈ boundaryCircle := label_mem ν hx τ
  set u := turn x y
  have hu := turn_mem x y
  have hcu : cdf ν s x u = τ := turn_label hs H hx ⟨hτ.1.le, hτ.2⟩
  have hu0 : 0 < u := by
    rcases eq_or_lt_of_le hu.1 with h | h
    · exfalso; rw [show u = 0 from h.symm, cdf_zero] at hcu; exact hτ.1.ne hcu
    · exact h
  have hyu : circleFrom x u = y := circleFrom_turn hx hy
  have hadd : ∀ w, circleFrom y w = circleFrom x (u + w) := fun w => by
    rw [← hyu]; unfold circleFrom
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hper : ∀ w, circleFrom x (w + 1) = circleFrom x w := fun w => by
    unfold circleFrom
    rw [show ((2 * Real.pi * (w + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_periodic]
  have harc : initialArc y (1 - u) = boundaryCircle \ initialArc x u := by
    ext z
    constructor
    · rintro ⟨hz, h⟩
      refine ⟨hz, fun h2 => ?_⟩
      have h3 : turn y z = turn x z - u + 1 := by
        have hw := turn_mem x z
        have e : circleFrom y (turn x z - u + 1) = z := by
          rw [hadd, show u + (turn x z - u + 1) = turn x z + 1 by ring, hper, circleFrom_turn hx hz]
        conv_lhs => rw [← e]
        exact turn_circleFrom hy ⟨by linarith [hw.1, hu.2], by linarith [h2.2]⟩
      linarith [(turn_mem x z).1]
    · rintro ⟨hz, h⟩
      have h2 : u ≤ turn x z := not_lt.1 fun h2 => h ⟨hz, h2⟩
      refine ⟨hz, ?_⟩
      have hw := turn_mem x z
      have h3 : turn y z = turn x z - u := by
        have e : circleFrom y (turn x z - u) = z := by
          rw [hadd, show u + (turn x z - u) = turn x z by ring, circleFrom_turn hx hz]
        conv_lhs => rw [← e]
        exact turn_circleFrom hy ⟨by linarith, by linarith [hw.2]⟩
      linarith [hw.2]
  have hc : cdf ν s y (1 - u) = 1 - τ := by
    have hsub : initialArc x u ⊆ boundaryCircle := fun z hz => hz.1
    rw [cdf, harc, measure_sdiff hsub (measurableSet_arc x u).nullMeasurableSet (measure_ne_top _ _),
      circle_mass H, arc_eq hs H, hcu, ← ENNReal.ofReal_sub _ (by nlinarith [hτ.1]),
      ENNReal.toReal_ofReal (by nlinarith [hτ.2])]
    field_simp
  rw [← hc, label_cdf hs H hy ⟨by linarith [hu.2], by linarith⟩, hadd, add_sub_cancel, circleFrom_one]

/-- What is used of the marked parent disk and of the starting point z of its lengths. -/
structure Parent (d : S05.MarkedD) (z : ℝ × ℝ) : Prop where
  left : 0 < z.1
  right : 0 < z.2
  length : CircleLength d.1.1.2.2 (z.1 + z.2)
  source : d.1.2 ∈ boundaryCircle
  target : d.2 = boundaryLabel d.1.1.2.2 d.1.2 (z.1 / (z.1 + z.2))

variable {d : S05.MarkedD} {z : ℝ × ℝ}

namespace Parent

lemma total (P : Parent d z) : 0 < z.1 + z.2 := add_pos P.left P.right

lemma target_mem (P : Parent d z) : d.2 ∈ boundaryCircle := P.target ▸ label_mem _ P.source _

/-- The point of height h on the side a, as a label from the target. -/
lemma point_eq (P : Parent d z) (a : Side) (h : ℝ) : (parentComponent d).point (S07.toBool a) h =
    boundaryLabel d.1.1.2.2 d.2 ((if S07.toBool a then h else -h) / (z.1 + z.2)) := by
  have : ((d.1.1.2.2 : Measure ℂ) univ).toReal = z.1 + z.2 := by
    rw [P.length.2.1, ENNReal.toReal_ofReal P.total.le]
  change boundaryLabel _ _ (_ / ((d.1.1.2.2 : Measure ℂ) univ).toReal) = _
  rw [this]

lemma point_mem (P : Parent d z) (a : Side) (h : ℝ) :
    (parentComponent d).point (S07.toBool a) h ∈ boundaryCircle := by
  rw [P.point_eq]; exact label_mem _ P.target_mem _

lemma point_cont (P : Parent d z) (a : Side) :
    Continuous fun h => (parentComponent d).point (S07.toBool a) h := by
  simp only [P.point_eq]
  refine (label_cont P.total P.length P.target_mem).comp ?_
  cases a <;> simp only [S07.toBool, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

/-- The label in [0,1) of a point of height h. -/
lemma cdf_point (P : Parent d z) (a : Side) {h : ℝ} (hh : h ∈ Ioo 0 (z.1 + z.2)) :
    cdf d.1.1.2.2 (z.1 + z.2) d.2 (turn d.2 ((parentComponent d).point (S07.toBool a) h)) =
      match a with | .left => 1 - h / (z.1 + z.2) | .right => h / (z.1 + z.2) := by
  have h0 : 0 < h / (z.1 + z.2) := div_pos hh.1 P.total
  have h1 : h / (z.1 + z.2) < 1 := (div_lt_one P.total).2 hh.2
  rw [P.point_eq]
  cases a
  · simp only [S07.toBool, Bool.false_eq_true, ite_false]
    rw [← label_add_one, show -h / (z.1 + z.2) + 1 = 1 - h / (z.1 + z.2) by ring]
    exact turn_label P.total P.length P.target_mem ⟨by linarith, by linarith⟩
  · simp only [S07.toBool, ite_true]
    exact turn_label P.total P.length P.target_mem ⟨h0.le, h1⟩

lemma point_inj (P : Parent d z) (a : Side) :
    InjOn (fun h => (parentComponent d).point (S07.toBool a) h) (Ioo 0 (z.1 + z.2)) := by
  intro h hh k hk e
  have e' := congrArg (fun y => cdf d.1.1.2.2 (z.1 + z.2) d.2 (turn d.2 y)) e
  simp only [P.cdf_point a hh, P.cdf_point a hk] at e'
  have : h / (z.1 + z.2) = k / (z.1 + z.2) := by cases a <;> simp only at e' <;> linarith
  exact (div_left_inj' P.total.ne').1 this

/-- The source is the top of the right side. -/
lemma point_right (P : Parent d z) : (parentComponent d).point (S07.toBool .right) z.2 = d.1.2 := by
  have ht := P.total
  have h := label_back ht P.length P.source (τ := z.1 / (z.1 + z.2))
    ⟨div_pos P.left ht, (div_lt_one ht).2 (by linarith [P.right])⟩
  rw [← P.target, show 1 - z.1 / (z.1 + z.2) = z.2 / (z.1 + z.2) by field_simp; ring] at h
  rw [P.point_eq]; simpa [S07.toBool] using h

lemma point_left (P : Parent d z) : (parentComponent d).point (S07.toBool .left) z.1 = d.1.2 := by
  have ht := P.total
  rw [← P.point_right, P.point_eq, P.point_eq]
  simp only [S07.toBool, Bool.false_eq_true, ite_false, ite_true]
  rw [← label_add_one, show -z.1 / (z.1 + z.2) + 1 = z.2 / (z.1 + z.2) by field_simp; ring]

lemma point_top (P : Parent d z) (a : Side) :
    (parentComponent d).point (S07.toBool a) (coordinate a z) = d.1.2 := by
  cases a
  · exact P.point_left
  · exact P.point_right

lemma coordinate_pos (P : Parent d z) (a : Side) : 0 < coordinate a z := by
  cases a; exacts [P.left, P.right]

lemma coordinate_lt (P : Parent d z) (a : Side) : coordinate a z < z.1 + z.2 := by
  cases a
  · change z.1 < _; linarith [P.right]
  · change z.2 < _; linarith [P.left]

/-- Points of a side below its top are not the source. -/
lemma point_ne_source (P : Parent d z) (a : Side) {h : ℝ} (hh : h ∈ Ioo 0 (coordinate a z)) :
    (parentComponent d).point (S07.toBool a) h ≠ d.1.2 := by
  rw [← P.point_top a]
  exact fun e => hh.2.ne (P.point_inj a ⟨hh.1, hh.2.trans (P.coordinate_lt a)⟩
    ⟨P.coordinate_pos a, P.coordinate_lt a⟩ e)

/-- Every other point of the circle is an inner point of one side. -/
theorem exists_height (P : Parent d z) {y : ℂ} (hy : y ∈ boundaryCircle) (h1 : y ≠ d.1.2)
    (h2 : y ≠ d.2) : ∃ a, ∃ h ∈ Ioo 0 (coordinate a z), (parentComponent d).point (S07.toBool a) h = y := by
  have ht := P.total
  set t := cdf d.1.1.2.2 (z.1 + z.2) d.2 (turn d.2 y)
  have hty : boundaryLabel d.1.1.2.2 d.2 t = y := label_cdf_turn ht P.length P.target_mem hy
  have htm : t ∈ Icc (0 : ℝ) 1 := cdf_mem ht P.length ⟨(turn_mem _ _).1, (turn_mem _ _).2.le⟩
  have hl0 : boundaryLabel d.1.1.2.2 d.2 0 = d.2 := by
    have := label_cdf ht P.length P.target_mem (left_mem_Icc.2 zero_le_one)
    rwa [cdf_zero, circleFrom_zero] at this
  have t0 : 0 < t := lt_of_le_of_ne htm.1 fun e => h2 (by rw [← hty, ← e, hl0])
  have t1 : t < 1 := lt_of_le_of_ne htm.2 fun e => h2 (by
    rw [← hty, e, show (1 : ℝ) = 0 + 1 by ring, label_add_one, hl0])
  rcases lt_trichotomy (t * (z.1 + z.2)) z.2 with h | h | h
  · refine ⟨.right, t * (z.1 + z.2), ⟨mul_pos t0 ht, h⟩, ?_⟩
    rw [P.point_eq]; simp only [S07.toBool, ite_true]
    rw [mul_div_cancel_right₀ _ ht.ne', hty]
  · exfalso; apply h1
    rw [← P.point_right, P.point_eq]; simp only [S07.toBool, ite_true]
    rw [← eq_div_of_mul_eq ht.ne' h, hty]
  · refine ⟨.left, (1 - t) * (z.1 + z.2), ⟨mul_pos (by linarith) ht, ?_⟩, ?_⟩
    · change _ < z.1; nlinarith
    · rw [P.point_eq]; simp only [S07.toBool, Bool.false_eq_true, ite_false]
      rw [show -((1 - t) * (z.1 + z.2)) / (z.1 + z.2) = t - 1 by field_simp; ring, ← label_add_one,
        sub_add_cancel, hty]

end Parent

end CriticalFK.P228
