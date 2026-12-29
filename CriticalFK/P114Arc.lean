import CriticalFK.P104Arc
import CriticalFK.P114Seam

/-! P114: the circle seen from a point `t` in the real coordinate `x ↦ t * cayley x`; the label of
a measure at a point is known as soon as the masses of the arcs near that point are known. No
regularity of the measure is asked elsewhere. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace CriticalFK.P114
open CriticalFK.S04
open MoT.Sk26 (rootAt)

/-- The point with real coordinate `x`, seen from `t`. -/
def pp (t : ℂ) (x : ℝ) : ℂ := t * cayley x

variable {t : ℂ}

theorem pp_norm (ht : ‖t‖ = 1) (x : ℝ) : ‖pp t x‖ = 1 := by
  unfold pp; rw [norm_mul, ht, one_mul]; exact P91.cayley_mem x

theorem cayley_ne (x : ℝ) : cayley x ≠ 1 := fun h => by
  rw [P91.cayley_eq] at h
  have h2 : 2 * Complex.I / ((x : ℂ) + Complex.I) = 0 := by linear_combination -h
  rw [div_eq_zero_iff] at h2
  rcases h2 with h2 | h2
  · simp at h2
  · exact absurd h2 (P91.den_ne x)

theorem t_ne (ht : ‖t‖ = 1) : t ≠ 0 := fun h => by rw [h, norm_zero] at ht; exact zero_ne_one ht

theorem pp_ne (ht : ‖t‖ = 1) (x : ℝ) : pp t x ≠ t := fun h =>
  cayley_ne x (mul_left_cancel₀ (t_ne ht) (h.trans (mul_one t).symm))

theorem pp_inj (ht : ‖t‖ = 1) {x y : ℝ} (h : pp t x = pp t y) : x = y :=
  P91.cayley_inj (mul_left_cancel₀ (t_ne ht) h)

theorem pp_cont (t : ℂ) : Continuous (pp t) := continuous_const.mul P91.continuous_cayley

theorem root_pp (ht : ‖t‖ = 1) (x : ℝ) : rootAt t (pp t x) = x := by
  unfold pp; rw [P104.rootAt_mul ht, P88.uncayley_cayley (by simp)]

theorem pp_surj (ht : ‖t‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) (h : z ≠ t) : ∃ x, pp t x = z := by
  have h0 := t_ne ht
  refine ⟨(rootAt t z).re, ?_⟩
  have h1 := P104.root_real ht hz h
  have h2 : ((rootAt t z).re : ℂ) = rootAt t z := by rw [h1, Complex.ofReal_re]
  have h3 : rootAt t z = uncayley (z / t) := by
    have := P104.rootAt_mul ht (z / t); rwa [mul_div_cancel₀ _ h0] at this
  unfold pp
  rw [h2, h3, P88.cayley_uncayley (by rw [Ne, div_eq_one_iff_eq h0]; exact h), mul_div_cancel₀ _ h0]

theorem turn_lt (ht : ‖t‖ = 1) {x y : ℝ} : turn t (pp t x) < turn t (pp t y) ↔ x < y := by
  have h := P104.root_le ht (pp_norm ht y) (pp_norm ht x) (pp_ne ht y) (pp_ne ht x)
  rw [root_pp ht, root_pp ht, Complex.ofReal_re, Complex.ofReal_re] at h
  rw [← not_le, ← not_le, h]

theorem turn_self (ht : ‖t‖ = 1) : turn t t = 0 := by
  unfold turn; rw [div_self (t_ne ht)]; simp

/-- The arc from `t` to the point `x`. -/
def arc (t : ℂ) (x : ℝ) : Set ℂ := initialArc t (turn t (pp t x))

theorem arc_eq (ht : ‖t‖ = 1) (x : ℝ) : arc t x = insert t (pp t '' Iio x) := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : z = t
    · exact Or.inl h
    · obtain ⟨y, rfl⟩ := pp_surj ht h1 h
      exact Or.inr ⟨y, (turn_lt ht).1 h2, rfl⟩
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · exact ⟨ht, by rw [turn_self ht]; exact (P104.turn_pos ht (pp_norm ht x) (pp_ne ht x)).1⟩
    · exact ⟨pp_norm ht y, (turn_lt ht).2 hy⟩

theorem arc_compl (ht : ‖t‖ = 1) (x : ℝ) : boundaryCircle = arc t x ∪ pp t '' Ici x ∧
    Disjoint (arc t x) (pp t '' Ici x) := by
  rw [arc_eq ht]
  constructor
  · ext z
    constructor
    · intro hz
      by_cases h : z = t
      · exact Or.inl (Or.inl h)
      · obtain ⟨y, rfl⟩ := pp_surj ht hz h
        rcases lt_or_ge y x with h1 | h1
        · exact Or.inl (Or.inr ⟨y, h1, rfl⟩)
        · exact Or.inr ⟨y, h1, rfl⟩
    · rintro ((rfl | ⟨y, -, rfl⟩) | ⟨y, -, rfl⟩)
      exacts [ht, pp_norm ht y, pp_norm ht y]
  · rw [disjoint_left]
    rintro z (rfl | ⟨y, hy, rfl⟩) ⟨w, hw, e⟩
    · exact pp_ne ht w e
    · have : w = y := pp_inj ht e
      subst this; exact absurd (mem_Iio.1 hy) (not_lt.2 (mem_Ici.1 hw))

variable {ν : Measure ℂ}

theorem high_mass (hν : ν boundaryCircleᶜ = 0) (ht : ‖t‖ = 1) (x : ℝ) :
    ν (arc t x) + ν (pp t '' Ici x) = ν univ := by
  obtain ⟨h1, h2⟩ := arc_compl ht x
  have hc : ν univ = ν boundaryCircle := by
    refine le_antisymm ?_ (measure_mono (subset_univ _))
    rw [← union_compl_self boundaryCircle]
    exact (measure_union_le _ _).trans (by rw [hν, add_zero])
  rw [hc, h1, measure_union' h2 (P91.measurableSet_arc _ _)]

/-- The label from the masses of the arcs. -/
theorem label_at (ht : ‖t‖ = 1) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) {x₀ : ℝ}
    (h0 : 0 < ENNReal.ofReal r * ν univ) (h1 : ENNReal.ofReal r * ν univ ≤ ν (arc t x₀))
    (h2 : ∀ x < x₀, ν (arc t x) < ENNReal.ofReal r * ν univ) : boundaryLabel ν t r = pp t x₀ := by
  have hx := P104.turn_pos ht (pp_norm ht x₀) (pp_ne ht x₀)
  have : IsLeast {u : ℝ | u ∈ Icc 0 1 ∧ ENNReal.ofReal (Int.fract r) * ν univ ≤ ν (initialArc t u)}
      (turn t (pp t x₀)) := by
    rw [Int.fract_eq_self.2 hr]
    refine ⟨⟨⟨hx.1.le, hx.2.le⟩, h1⟩, ?_⟩
    rintro u ⟨⟨hu0, -⟩, hu⟩
    by_contra hlt
    rw [not_le] at hlt
    rcases hu0.eq_or_lt with h | h
    · rw [← h, P91.arc_zero, measure_empty] at hu
      exact absurd h0 (not_lt.2 hu)
    · have hu1 : u ∈ Ico (0 : ℝ) 1 := ⟨hu0, hlt.trans hx.2⟩
      have e : turn t (circleFrom t u) = u := P91.turn_circleFrom ht hu1
      have hne : circleFrom t u ≠ t := fun k => by
        rw [k, turn_self ht] at e; exact h.ne e
      obtain ⟨x, hx'⟩ := pp_surj ht (P91.circleFrom_mem ht u) hne
      have e2 : turn t (pp t x) = u := by rw [hx', e]
      have := h2 x ((turn_lt ht).1 (by rw [e2]; exact hlt))
      unfold arc at this
      rw [e2] at this
      exact absurd hu (not_le.2 this)
  unfold boundaryLabel
  rw [this.csInf_eq]
  exact P91.circleFrom_turn ht (pp_norm ht x₀)

theorem scale_mass {m q : ℝ} (hm : ν univ = ENNReal.ofReal m) (hq : 0 ≤ q) (hqm : q < m) :
    ENNReal.ofReal (q / m) * ν univ = ENNReal.ofReal q := by
  have h0 : 0 < m := hq.trans_lt hqm
  rw [hm, ← ENNReal.ofReal_mul (div_nonneg hq h0.le), div_mul_cancel₀ _ h0.ne']

/-- Labels on the side which leaves `t` counterclockwise. -/
theorem label_low (ht : ‖t‖ = 1) {m q : ℝ} (hm : ν univ = ENNReal.ofReal m) (hq : 0 < q) (hqm : q < m)
    {x₀ : ℝ} (h1 : ν (arc t x₀) = ENNReal.ofReal q)
    (h2 : ∀ x < x₀, ν (arc t x) < ENNReal.ofReal q) : boundaryLabel ν t (q / m) = pp t x₀ := by
  have e := scale_mass hm hq.le hqm
  refine label_at ht ⟨div_nonneg hq.le (hq.trans hqm).le, (div_lt_one (hq.trans hqm)).2 hqm⟩ ?_ ?_ ?_
  · rw [e]; exact ENNReal.ofReal_pos.2 hq
  · rw [e, h1]
  · intro x hx; rw [e]; exact h2 x hx

/-- Labels on the side which leaves `t` clockwise. -/
theorem label_high (hν : ν boundaryCircleᶜ = 0) (ht : ‖t‖ = 1) {m q : ℝ} (hm : ν univ = ENNReal.ofReal m)
    (hq : 0 < q) (hqm : q < m) {x₀ : ℝ} (h1 : ν (pp t '' Ici x₀) = ENNReal.ofReal q)
    (h2 : ∀ x < x₀, ENNReal.ofReal q < ν (pp t '' Ici x)) : boundaryLabel ν t (-q / m) = pp t x₀ := by
  have h0 := hq.trans hqm
  have e : ENNReal.ofReal ((m - q) / m) * ν univ = ENNReal.ofReal (m - q) :=
    scale_mass hm (by linarith) (by linarith)
  have hs : ENNReal.ofReal (m - q) + ENNReal.ofReal q = ν univ := by
    rw [hm, ← ENNReal.ofReal_add (by linarith) hq.le, sub_add_cancel]
  rw [← P91.label_add_one, show -q / m + 1 = (m - q) / m by field_simp; ring]
  refine label_at ht ⟨div_nonneg (by linarith) h0.le, (div_lt_one h0).2 (by linarith)⟩ ?_ ?_ ?_
  · rw [e]; exact ENNReal.ofReal_pos.2 (by linarith)
  · rw [e]
    have := high_mass hν ht x₀
    rw [h1, ← hs] at this
    exact ((ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 this).ge
  · intro x hx
    rw [e]
    by_contra hle
    rw [not_lt] at hle
    have h3 := high_mass hν ht x
    have h4 : ν univ < ν univ := by
      calc ν univ = ENNReal.ofReal (m - q) + ENNReal.ofReal q := hs.symm
        _ < ENNReal.ofReal (m - q) + ν (pp t '' Ici x) := ENNReal.add_lt_add_left ENNReal.ofReal_ne_top (h2 x hx)
        _ ≤ ν (arc t x) + ν (pp t '' Ici x) := by gcongr
        _ = ν univ := h3
    exact lt_irrefl _ h4

/-! ### The converse for a length measure of the circle -/

variable {s : ℝ}

theorem arc_lt (hs : 0 < s) (H : CircleLength ν s) (ht : ‖t‖ = 1) {x y : ℝ} (h : x < y) :
    ν (arc t x) < ν (arc t y) := by
  have a := P104.turn_pos ht (pp_norm ht x) (pp_ne ht x)
  have b := P104.turn_pos ht (pp_norm ht y) (pp_ne ht y)
  have h1 := P91.cdf_strict hs H (x := t) ht ⟨a.1.le, a.2.le⟩ ⟨b.1.le, b.2.le⟩ ((turn_lt ht).2 h)
  have h2 := (P91.cdf_mem hs H (x := t) ⟨a.1.le, a.2.le⟩).1
  unfold arc
  rw [P91.arc_eq hs H, P91.arc_eq hs H]
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (h2.trans_lt h1) hs)).2 (mul_lt_mul_of_pos_right h1 hs)

theorem exists_low (hs : 0 < s) (H : CircleLength ν s) (ht : ‖t‖ = 1) {q : ℝ} (hq : 0 < q) (hqs : q < s) :
    ∃ x₀, boundaryLabel ν t (q / s) = pp t x₀ ∧ ν (arc t x₀) = ENNReal.ofReal q := by
  have hr : q / s ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hq.le hs.le, (div_lt_one hs).2 hqs⟩
  have h1 := P91.turn_label hs H (x := t) ht hr
  have hne : boundaryLabel ν t (q / s) ≠ t := fun h => by
    rw [h, turn_self ht, P91.cdf_zero] at h1; exact (div_pos hq hs).ne h1
  obtain ⟨x₀, hx⟩ := pp_surj ht (P91.label_mem ν (x := t) ht (q / s)) hne
  refine ⟨x₀, hx.symm, ?_⟩
  unfold arc
  rw [hx, P91.arc_eq hs H, h1, div_mul_cancel₀ _ hs.ne']

theorem exists_high (hs : 0 < s) (H : CircleLength ν s) (ht : ‖t‖ = 1) {q : ℝ} (hq : 0 < q) (hqs : q < s) :
    ∃ x₀, boundaryLabel ν t (-q / s) = pp t x₀ ∧ ν (pp t '' Ici x₀) = ENNReal.ofReal q := by
  obtain ⟨x₀, h1, h2⟩ := exists_low hs H ht (q := s - q) (by linarith) (by linarith)
  refine ⟨x₀, ?_, ?_⟩
  · rw [← h1, ← P91.label_add_one, show -q / s + 1 = (s - q) / s by field_simp; ring]
  · have := high_mass H.1 ht x₀
    rw [h2, H.2.1, show ENNReal.ofReal s = ENNReal.ofReal (s - q) + ENNReal.ofReal q by
      rw [← ENNReal.ofReal_add (by linarith) hq.le, sub_add_cancel]] at this
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 this

/-! ### An increasing inverse of the boundary values -/

theorem mono_inverse {g κ : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hκ : ContinuousOn κ J) (hg : ∀ y ∈ J, ∃ c, 0 < c ∧ HasStrictDerivAt g c (κ y))
    (hinv : ∀ y ∈ J, g (κ y) = y) : StrictMonoOn κ J := by
  refine strictMonoOn_of_deriv_pos hJc hκ fun y hy => ?_
  rw [hJ.interior_eq] at hy
  obtain ⟨c, hc, h1⟩ := hg y hy
  have h2 := h1.of_local_left_inverse (hκ.continuousAt (hJ.mem_nhds hy)) hc.ne'
    (Filter.eventually_of_mem (hJ.mem_nhds hy) hinv)
  rw [h2.hasDerivAt.deriv]
  exact inv_pos.2 hc

theorem image_low {κ : ℝ → ℝ} {J : Set ℝ} (hκ : ContinuousOn κ J) (hm : StrictMonoOn κ J)
    (hJ : ∀ y ∈ J, Iic y ⊆ J) (hlow : ∀ L, ∀ y ∈ J, ∃ y' ≤ y, κ y' < L) {y : ℝ} (hy : y ∈ J) :
    κ '' Iio y = Iio (κ y) := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact hm (hJ y hy (mem_Iic.2 (mem_Iio.1 hz).le)) hy hz
  · obtain ⟨y', h1, h2⟩ := hlow x y hy
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc h1 (hκ.mono fun w hw => hJ y hy hw.2)
      ⟨h2.le, (mem_Iio.1 hx).le⟩
    exact ⟨z, lt_of_le_of_ne hz.2 fun h => by rw [h] at hx; exact lt_irrefl _ (mem_Iio.1 hx), rfl⟩

theorem image_high {κ : ℝ → ℝ} {J : Set ℝ} (hκ : ContinuousOn κ J) (hm : StrictMonoOn κ J)
    (hJ : ∀ y ∈ J, Ici y ⊆ J) (hup : ∀ L, ∀ y ∈ J, ∃ y' ≥ y, L < κ y') {y : ℝ} (hy : y ∈ J) :
    κ '' Ici y = Ici (κ y) := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact hm.monotoneOn hy (hJ y hy hz) hz
  · obtain ⟨y', h1, h2⟩ := hup x y hy
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc h1 (hκ.mono fun w hw => hJ y hy hw.1) ⟨hx, h2.le⟩
    exact ⟨z, hz.1, rfl⟩

end CriticalFK.P114
