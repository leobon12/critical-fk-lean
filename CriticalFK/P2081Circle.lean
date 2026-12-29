import CriticalFK.P2067Rim
import CriticalFK.P1867Part

/-! P2081, circle. Two rims (lengths ν, ν' with base points x, x', the same direction) have an arc in common, which is not the whole circle, and on this arc ν' is a multiple of ν. Then the places on the arc correspond by
the affine map of the two intervals (`arc_affine`, `path_affine`), so parts between equal fractions are equal (`part_same`). Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2081
open S04 (boundaryCircle CircleLength boundaryLabel circleFrom initialArc turn)
open P91 (cdf)
open P1480 (turnTo)

/-- Two intervals which are equal modulo 1, one of them shorter than 1. -/
theorem same_interval {p q c d : ℝ} (hpq : p < q) (h1 : q - p < 1) (h2 : d - c ≤ 1) (h : ∀ y ∈ Icc p q, ∃ m : ℤ, y + m ∈ Icc c d)
    (h' : ∀ y ∈ Icc c d, ∃ m : ℤ, y + m ∈ Icc p q) : ∃ m : ℤ, c = p + m ∧ d = q + m := by
  obtain ⟨m, m1, m2⟩ := h p ⟨le_rfl, hpq.le⟩
  obtain ⟨n, n1, n2⟩ := h q ⟨hpq.le, le_rfl⟩
  have e1 : c = p + m := by
    refine m1.antisymm (not_lt.1 fun hlt => ?_)
    obtain ⟨y, y1, y2⟩ := exists_between (max_lt hlt (show q + m - 1 < p + m by linarith))
    obtain ⟨k, k1, k2⟩ := h' y ⟨(le_max_left _ _).trans y1.le, y2.le.trans m2⟩
    have y3 := (le_max_right _ _).trans_lt y1
    have k3 : (-m : ℝ) < k := by linarith
    have k4 : -m + 1 ≤ k := by exact_mod_cast k3
    have k5 : (-m + 1 : ℝ) ≤ k := by exact_mod_cast k4
    linarith
  have e2 : d = q + n := by
    refine (n2.antisymm (not_lt.1 fun hlt => ?_)).symm
    obtain ⟨y, y1, y2⟩ := exists_between (lt_min hlt (show q + n < p + n + 1 by linarith))
    obtain ⟨k, k1, k2⟩ := h' y ⟨n1.trans y1.le, y2.le.trans (min_le_left _ _)⟩
    have y3 := y2.trans_le (min_le_right _ _)
    have k3 : (k : ℝ) < -n := by linarith
    have k4 : k ≤ -n - 1 := by have : k < -n := by exact_mod_cast k3
                               omega
    have k5 : (k : ℝ) ≤ -n - 1 := by exact_mod_cast k4
    linarith
  have a1 : (n : ℝ) - m < 1 := by linarith
  have a2 : (-1 : ℝ) < n - m := by linarith
  have a3 : n - m < 1 := by exact_mod_cast a1
  have a4 : -1 < n - m := by exact_mod_cast a2
  obtain rfl : n = m := by omega
  exact ⟨n, e1, e2⟩

theorem from_int (x : ℂ) (u : ℝ) (m : ℤ) : circleFrom x (u + m) = circleFrom x u := by
  unfold circleFrom
  congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
  push_cast; ring

theorem from_eq {x : ℂ} (hx : x ∈ boundaryCircle) {u v : ℝ} (h : circleFrom x u = circleFrom x v) : ∃ m : ℤ, v + m = u := by
  have key (w : ℝ) : circleFrom x (Int.fract w) = circleFrom x w := by
    rw [← from_int x (Int.fract w) ⌊w⌋, Int.fract_add_floor]
  have := P91.circleFrom_inj hx ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩ ⟨Int.fract_nonneg v, Int.fract_lt_one v⟩ (by rw [key, key, h])
  refine ⟨⌊u⌋ - ⌊v⌋, ?_⟩
  have a := Int.fract_add_floor u
  have b := Int.fract_add_floor v
  push_cast; linarith

theorem from_from (x : ℂ) (u v : ℝ) : circleFrom (circleFrom x u) v = circleFrom x (u + v) := by
  unfold circleFrom
  rw [mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

section Length
variable {ν : Measure ℂ} {s : ℝ} {x : ℂ}

/-- An arc by length is an arc by angle. -/
theorem label_image (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    boundaryLabel ν x '' Icc (cdf ν s x p) (cdf ν s x q) = circleFrom x '' Icc p q := by
  have m := P91.cdf_strict hs H hx
  ext z
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨u, hu, rfl⟩ := P91.cdf_surj hs H hx (t := T) ⟨(P91.cdf_mem hs H hp).1.trans hT.1, hT.2.trans (P91.cdf_mem hs H hq).2⟩
    exact ⟨u, ⟨(m.le_iff_le hp hu).1 hT.1, (m.le_iff_le hu hq).1 hT.2⟩, (P91.label_cdf hs H hx hu).symm⟩
  · rintro ⟨u, hu, rfl⟩
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hp.1.trans hu.1, hu.2.trans hq.2⟩
    exact ⟨_, ⟨(m.le_iff_le hp hu').2 hu.1, (m.le_iff_le hu' hq).2 hu.2⟩, P91.label_cdf hs H hx hu'⟩

/-- The half open arc between two angles. -/
theorem arc_between (hx : x ∈ boundaryCircle) {p y : ℝ} (hp : 0 ≤ p) (hy : y ≤ 1) : circleFrom x '' Ico p y = initialArc x y \ initialArc x p := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have e := P91.turn_circleFrom hx ⟨hp.trans hu.1, hu.2.trans_le hy⟩
    exact ⟨⟨P91.circleFrom_mem hx u, by rw [e]; exact hu.2⟩, fun h => absurd h.2 (by rw [e]; exact not_lt.2 hu.1)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨turn x z, ⟨not_lt.1 fun h => h3 ⟨h1, h⟩, h2⟩, P91.circleFrom_turn hx h1⟩

theorem arc_length (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) {p y : ℝ} (hp : 0 ≤ p) (hpy : p ≤ y) (hy : y ≤ 1) :
    (ν (circleFrom x '' Ico p y)).toReal = s * (cdf ν s x y - cdf ν s x p) := by
  have := P91.CircleLength.finite H
  rw [arc_between hx hp hy, measure_sdiff (P91.arc_mono x hpy) (P91.measurableSet_arc x p).nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono (P91.arc_mono x hpy)) (measure_ne_top _ _)]
  unfold P91.cdf
  field_simp

/-- **A common arc**: the places on it correspond by the affine map between the two intervals. -/
theorem arc_affine {ν' : Measure ℂ} {s' : ℝ} {x' : ℂ} (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) (hs' : 0 < s') (H' : CircleLength ν' s') (hx' : x' ∈ boundaryCircle)
    {α β α' β' : ℝ} (h0 : 0 ≤ α) (h1 : α < β) (h2 : β ≤ 1) (hne : ¬(α = 0 ∧ β = 1)) (h0' : 0 ≤ α') (h1' : α' < β') (h2' : β' ≤ 1)
    (hJ : boundaryLabel ν x '' Icc α β = boundaryLabel ν' x' '' Icc α' β') {c : ℝ≥0∞}
    (hc : ∀ E : Set ℂ, MeasurableSet E → E ⊆ boundaryLabel ν x '' Icc α β → ν' E = c * ν E) :
    ∀ T ∈ Icc α β, boundaryLabel ν' x' (α' + (T - α) * ((β' - α') / (β - α))) = boundaryLabel ν x T := by
  have m := P91.cdf_strict hs H hx
  have m' := P91.cdf_strict hs' H' hx'
  obtain ⟨p, hp, rfl⟩ := P91.cdf_surj hs H hx (t := α) ⟨h0, h1.le.trans h2⟩
  obtain ⟨q, hq, rfl⟩ := P91.cdf_surj hs H hx (t := β) ⟨h0.trans h1.le, h2⟩
  obtain ⟨p', hp', rfl⟩ := P91.cdf_surj hs' H' hx' (t := α') ⟨h0', h1'.le.trans h2'⟩
  obtain ⟨q', hq', rfl⟩ := P91.cdf_surj hs' H' hx' (t := β') ⟨h0'.trans h1'.le, h2'⟩
  have hpq := (m.lt_iff_lt hp hq).1 h1
  have hpq' := (m'.lt_iff_lt hp' hq').1 h1'
  rw [label_image hs H hx hp hq] at hJ hc
  rw [label_image hs' H' hx' hp' hq'] at hJ
  have hlt : q - p < 1 := by
    by_contra h
    have e1 : p = 0 := by linarith [hp.1, hq.2, not_lt.1 h]
    have e2 : q = 1 := by linarith [hp.1, hq.2, not_lt.1 h]
    exact hne ⟨by rw [e1, P91.cdf_zero], by rw [e2, P91.cdf_one hs H]⟩
  -- the second base point
  set θ := turn x x' with hθ
  have ex : circleFrom x θ = x' := P91.circleFrom_turn hx hx'
  have shift (v : ℝ) : circleFrom x' v = circleFrom x (θ + v) := by rw [← from_from, ex]
  obtain ⟨k, k1, k2⟩ := same_interval (p := p) (q := q) (c := θ + p') (d := θ + q') hpq hlt (by linarith [hp'.1, hq'.2])
    (fun y hy => by
      obtain ⟨v, hv, e⟩ := hJ.subset (mem_image_of_mem _ hy)
      rw [shift] at e
      obtain ⟨k, hk⟩ := from_eq hx e
      exact ⟨k, by rw [hk]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩)
    (fun y hy => by
      obtain ⟨v, hv, e⟩ := hJ.superset (mem_image_of_mem (circleFrom x') (show y - θ ∈ Icc p' q' from ⟨by linarith [hy.1], by linarith [hy.2]⟩))
      rw [shift, add_sub_cancel] at e
      obtain ⟨k, hk⟩ := from_eq hx e
      exact ⟨k, by rw [hk]; exact hv⟩)
  have move (y : ℝ) : circleFrom x' (y - p + p') = circleFrom x y := by
    rw [shift, show θ + (y - p + p') = y + k by linarith, from_int]
  -- lengths
  have len (y : ℝ) (hy : y ∈ Icc p q) : s' * (cdf ν' s' x' (y - p + p') - cdf ν' s' x' p') = c.toReal * (s * (cdf ν s x y - cdf ν s x p)) := by
    have e : circleFrom x' '' Ico p' (y - p + p') = circleFrom x '' Ico p y := by
      ext z
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨v - p' + p, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
        rw [← move]; congr 1; ring
      · rintro ⟨v, hv, rfl⟩
        exact ⟨_, ⟨by linarith [hv.1], by linarith [hv.2]⟩, move v⟩
    have hm : MeasurableSet (circleFrom x '' Ico p y) := by
      rw [arc_between hx hp.1 (hy.2.trans hq.2)]
      exact (P91.measurableSet_arc _ _).diff (P91.measurableSet_arc _ _)
    have h := congrArg ENNReal.toReal (hc _ hm (image_mono fun v hv => ⟨hv.1, hv.2.le.trans hy.2⟩))
    rw [ENNReal.toReal_mul, arc_length hs H hx hp.1 hy.1 (hy.2.trans hq.2), ← e, arc_length hs' H' hx' hp'.1 (by linarith [hy.1]) (by linarith [hy.2, hq'.2])] at h
    exact h
  have whole := len q ⟨hpq.le, le_rfl⟩
  rw [show q - p + p' = q' by linarith] at whole
  intro T hT
  obtain ⟨y, hy, rfl⟩ := P91.cdf_surj hs H hx (t := T) ⟨h0.trans hT.1, hT.2.trans h2⟩
  have hy' : y ∈ Icc p q := ⟨(m.le_iff_le hp hy).1 hT.1, (m.le_iff_le hy hq).1 hT.2⟩
  have hl := len y hy'
  have key : cdf ν' s' x' p' + (cdf ν s x y - cdf ν s x p) * ((cdf ν' s' x' q' - cdf ν' s' x' p') / (cdf ν s x q - cdf ν s x p)) = cdf ν' s' x' (y - p + p') := by
    have d : cdf ν s x q - cdf ν s x p ≠ 0 := (sub_pos.2 h1).ne'
    have e1 : s' * (cdf ν' s' x' q' - cdf ν' s' x' p') * (cdf ν s x y - cdf ν s x p) = s' * (cdf ν' s' x' (y - p + p') - cdf ν' s' x' p') * (cdf ν s x q - cdf ν s x p) := by
      rw [whole, hl]; ring
    have e2 : (cdf ν' s' x' q' - cdf ν' s' x' p') * (cdf ν s x y - cdf ν s x p) = (cdf ν' s' x' (y - p + p') - cdf ν' s' x' p') * (cdf ν s x q - cdf ν s x p) :=
      mul_left_cancel₀ hs'.ne' (by linarith)
    rw [← sub_eq_zero]
    field_simp
    linarith
  rw [key, P91.label_cdf hs' H' hx' ⟨by linarith [hp'.1, hy'.1], by linarith [hq'.2, hy'.2]⟩, move, P91.label_cdf hs H hx hy]

/-- The same for the two directions. -/
theorem path_affine {ν' : Measure ℂ} {s' : ℝ} {x' : ℂ} (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) (hs' : 0 < s') (H' : CircleLength ν' s') (hx' : x' ∈ boundaryCircle)
    (l : Bool) {α β α' β' : ℝ} (h0 : 0 ≤ α) (h1 : α < β) (h2 : β ≤ 1) (hne : ¬(α = 0 ∧ β = 1)) (h0' : 0 ≤ α') (h1' : α' < β') (h2' : β' ≤ 1)
    (hJ : (fun T => boundaryLabel ν x (turnTo l T)) '' Icc α β = (fun T => boundaryLabel ν' x' (turnTo l T)) '' Icc α' β') {c : ℝ≥0∞}
    (hc : ∀ E : Set ℂ, MeasurableSet E → E ⊆ (fun T => boundaryLabel ν x (turnTo l T)) '' Icc α β → ν' E = c * ν E) :
    ∀ T ∈ Icc α β, boundaryLabel ν' x' (turnTo l (α' + (T - α) * ((β' - α') / (β - α)))) = boundaryLabel ν x (turnTo l T) := by
  cases l with
  | false =>
    simp only [turnTo, Bool.false_eq_true, ite_false] at hJ hc ⊢
    exact arc_affine hs H hx hs' H' hx' h0 h1 h2 hne h0' h1' h2' hJ hc
  | true =>
    simp only [turnTo, ite_true] at hJ hc ⊢
    have flip (μ : Measure ℂ) (w : ℂ) (a b : ℝ) : (fun T => boundaryLabel μ w (1 - T)) '' Icc a b = boundaryLabel μ w '' Icc (1 - b) (1 - a) := by
      rw [← image_const_sub_Icc, image_image]
    rw [flip] at hc
    rw [flip, flip] at hJ
    intro T hT
    have h := arc_affine hs H hx hs' H' hx' (α := 1 - β) (β := 1 - α) (α' := 1 - β') (β' := 1 - α') (by linarith) (by linarith) (by linarith)
      (fun h => hne ⟨by linarith [h.2], by linarith [h.1]⟩) (by linarith) (by linarith) (by linarith) hJ hc (1 - T) ⟨by linarith [hT.2], by linarith [hT.1]⟩
    rw [← h]
    congr 1
    have d : β - α ≠ 0 := (sub_pos.2 h1).ne'
    have d' : 1 - α - (1 - β) ≠ 0 := by rw [show 1 - α - (1 - β) = β - α by ring]; exact d
    field_simp
    ring

end Length

/-- **Parts between equal fractions.** f and f' run along the two arcs. -/
theorem part_same {X : Type*} {f f' : ℝ → X} {U W U' W' : ℝ} (h : U < W) (hW : W ≤ 1) (h' : U' < W') (hW' : W' ≤ 1)
    (hf : ∀ T ∈ Icc U W, f' (U' + (T - U) * ((W' - U') / (W - U))) = f T) (s t : ℚ) :
    (if P1867.cutAt U' W' s < P1867.cutAt U' W' (min t 1) ∧ P1867.cutAt U' W' s < 1 then f' '' Icc (P1867.cutAt U' W' s) (min (P1867.cutAt U' W' (min t 1)) 1) else ∅) =
      if P1867.cutAt U W s < P1867.cutAt U W (min t 1) ∧ P1867.cutAt U W s < 1 then f '' Icc (P1867.cutAt U W s) (min (P1867.cutAt U W (min t 1)) 1) else ∅ := by
  have hd := sub_pos.2 h
  have hd' := sub_pos.2 h'
  have top : max (((min t 1 : ℚ)) : ℝ) 0 ≤ 1 := max_le (by exact_mod_cast min_le_right t 1) zero_le_one
  have bot : (0 : ℝ) ≤ max (((min t 1 : ℚ)) : ℝ) 0 := le_max_right _ _
  have bot' : (0 : ℝ) ≤ max (s : ℝ) 0 := le_max_right _ _
  unfold P1867.cutAt
  generalize max (((min t 1 : ℚ)) : ℝ) 0 = τ at *
  generalize max (s : ℝ) 0 = σ at *
  have e1 : (U' + σ * (W' - U') < U' + τ * (W' - U') ∧ U' + σ * (W' - U') < 1) ↔ σ < τ := by
    constructor
    · rintro ⟨a, -⟩; exact lt_of_mul_lt_mul_right (by linarith) hd'.le
    · intro a
      have := mul_lt_mul_of_pos_right a hd'
      exact ⟨by linarith, by nlinarith⟩
  have e2 : (U + σ * (W - U) < U + τ * (W - U) ∧ U + σ * (W - U) < 1) ↔ σ < τ := by
    constructor
    · rintro ⟨a, -⟩; exact lt_of_mul_lt_mul_right (by linarith) hd.le
    · intro a
      have := mul_lt_mul_of_pos_right a hd
      exact ⟨by linarith, by nlinarith⟩
  simp only [e1, e2]
  split_ifs with hσ
  swap
  · rfl
  rw [min_eq_left (by nlinarith), min_eq_left (by nlinarith)]
  have hk : 0 < (W' - U') / (W - U) := div_pos hd' hd
  have hk' : (W' - U') / (W - U) * (W - U) = W' - U' := div_mul_cancel₀ _ hd.ne'
  generalize (W' - U') / (W - U) = k at *
  ext z
  constructor
  · rintro ⟨T, ⟨a1, a2⟩, rfl⟩
    have b : U ≤ U + (T - U') / k ∧ U + (T - U') / k ≤ W := by
      constructor
      · have : 0 ≤ (T - U') / k := div_nonneg (by nlinarith) hk.le
        linarith
      · have : (T - U') / k ≤ W - U := (div_le_iff₀ hk).2 (by nlinarith)
        linarith
    refine ⟨U + (T - U') / k, ⟨?_, ?_⟩, ?_⟩
    · have : σ * (W - U) ≤ (T - U') / k := (le_div_iff₀ hk).2 (by rw [mul_assoc, mul_comm (W - U), hk']; linarith)
      linarith
    · have : (T - U') / k ≤ τ * (W - U) := (div_le_iff₀ hk).2 (by rw [mul_assoc, mul_comm (W - U), hk']; linarith)
      linarith
    · rw [← hf _ b]
      congr 1
      field_simp
      ring
  · rintro ⟨T, ⟨a1, a2⟩, rfl⟩
    refine ⟨_, ⟨?_, ?_⟩, hf T ⟨by nlinarith, by nlinarith⟩⟩
    · have : σ * (W - U) * k ≤ (T - U) * k := mul_le_mul_of_nonneg_right (by linarith) hk.le
      rw [mul_assoc, mul_comm (W - U), hk'] at this; linarith
    · have : (T - U) * k ≤ τ * (W - U) * k := mul_le_mul_of_nonneg_right (by linarith) hk.le
      rw [mul_assoc, mul_comm (W - U), hk'] at this; linarith

end CriticalFK.P2081
#print axioms CriticalFK.P2081.path_affine
#print axioms CriticalFK.P2081.part_same
