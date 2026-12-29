import CriticalFK.P751Maximal
import CriticalFK.F04BoundaryPolarity
import CriticalFK.P149CornerLaw

/-! After a visit near the axes the corner path is unlikely to be large, uniformly in
the start: the maximal inequality compares this with a near visit of the raw pair. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P751
open F04 S07

def dq : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0

theorem exists_dq {a b : ℝ≥0} (h : a < b) : ∃ i, a < dq i ∧ dq i < b :=
  (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h)

/-- The raw pair started at `z` comes close to an axis up to time `T`. -/
def near (T : ℝ≥0) (z : ℝ × ℝ) (ρ : ℝ) : Set CadlagPath :=
  {w | ∃ i, dq i ≤ T ∧ (|z.1 + (w.val (dq i)).1| < ρ ∨ |z.2 + (w.val (dq i)).2| < ρ)}

theorem measurable_at (t : ℝ≥0) : Measurable fun w : CadlagPath => w.val t :=
  (measurable_pi_apply t).comp measurable_subtype_coe

theorem measurableSet_near (T : ℝ≥0) (z : ℝ × ℝ) (ρ : ℝ) : MeasurableSet (near T z ρ) := by
  have he : near T z ρ = ⋃ i, {_w | dq i ≤ T} ∩
      ({w | |z.1 + (w.val (dq i)).1| < ρ} ∪ {w | |z.2 + (w.val (dq i)).2| < ρ}) := by
    ext w; simp [near]
  rw [he]
  refine .iUnion fun i => (MeasurableSet.const _).inter ?_
  have h1 : Measurable fun w : CadlagPath => |z.1 + (w.val (dq i)).1| :=
    continuous_abs.measurable.comp (measurable_const.add (measurable_at _).fst)
  have h2 : Measurable fun w : CadlagPath => |z.2 + (w.val (dq i)).2| :=
    continuous_abs.measurable.comp (measurable_const.add (measurable_at _).snd)
  exact (measurableSet_lt h1 measurable_const).union (measurableSet_lt h2 measurable_const)

theorem near_small {P : Measure CadlagPath} (hP : IsCauchyPairLaw P) {z : ℝ × ℝ}
    (hz : z ∈ positiveQuadrant) (T : ℝ≥0) {θ : ℝ≥0∞} (hθ : θ ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ P (near T z ρ) ≤ θ := by
  letI := hP.1
  have hanti : Antitone fun n : ℕ => near T z (1 / ((n : ℝ) + 1)) := by
    rintro n m hnm w ⟨i, hi, h⟩
    have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by
        have : (n : ℝ) ≤ m := by exact_mod_cast hnm
        linarith)
    exact ⟨i, hi, h.imp (·.trans_le hle) (·.trans_le hle)⟩
  have h0 : P (⋂ n : ℕ, near T z (1 / ((n : ℝ) + 1))) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [Boundary.raw_axes_avoided hP hz] with w hw hmem
    obtain ⟨e, he, h⟩ := hw.2 T
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
    obtain ⟨i, hi, h1 | h1⟩ := mem_iInter.1 hmem n
    · exact absurd ((h _ hi).1.trans_lt h1) (not_lt.2 hn.le)
    · exact absurd ((h _ hi).2.trans_lt h1) (not_lt.2 hn.le)
  have hl := tendsto_measure_iInter_atTop (μ := P)
    (fun n : ℕ => (measurableSet_near T z (1 / ((n : ℝ) + 1))).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [h0] at hl
  obtain ⟨n, hn⟩ := (hl.eventually_le_const (pos_iff_ne_zero.2 hθ)).exists
  exact ⟨_, by positivity, hn⟩

/-- A small coordinate, and at the same time or later a large value. -/
def rise (T : ℝ≥0) (δ η : ℝ) : Set CornerPath :=
  {v | ∃ t r : ℝ≥0, t ≤ r ∧ r < T ∧ (r : ℝ≥0∞) < v.1 ∧
    ((v.2.val t).1 < δ ∨ (v.2.val t).2 < δ) ∧ η < ‖v.2.val r‖}

def riseSet (T : ℝ≥0) (δ η : ℝ) (t : ℝ≥0) : Set CoordinatePath :=
  {f | t < T ∧ η < ‖f t‖ ∧ ∃ i, dq i ≤ t ∧ ((f (dq i)).1 < δ ∨ (f (dq i)).2 < δ)}

theorem measurableSet_riseSet (T : ℝ≥0) (δ η : ℝ) (t : ℝ≥0) :
    MeasurableSet (riseSet T δ η t) := by
  have he : riseSet T δ η t = {_f | t < T} ∩ ({f | η < ‖f t‖} ∩ ⋃ i, {_f | dq i ≤ t} ∩
      ({f | (f (dq i)).1 < δ} ∪ {f | (f (dq i)).2 < δ})) := by
    ext f; simp [riseSet]
  rw [he]
  refine (MeasurableSet.const _).inter ((measurableSet_lt measurable_const
    (measurable_pi_apply t).norm).inter (.iUnion fun i => (MeasurableSet.const _).inter ?_))
  exact (measurableSet_lt (measurable_pi_apply (dq i)).fst measurable_const).union
    (measurableSet_lt (measurable_pi_apply (dq i)).snd measurable_const)

theorem right_interval {p : ℝ≥0 → Prop} {t : ℝ≥0} (h : ∀ᶠ s in 𝓝[>] t, p s) :
    ∃ u, t < u ∧ ∀ s, t < s → s < u → p s := by
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one t)).1 h
  exact ⟨u, hu, fun s h1 h2 => hsub ⟨h1, h2⟩⟩

theorem rise_subset (T : ℝ≥0) (δ η : ℝ) :
    rise T δ η ⊆ cornerHit (riseSet T δ η) (range dq) := by
  rintro v ⟨t, r, htr, hrT, hrv, hs, hb⟩
  have hc (s : ℝ≥0) : Tendsto v.2.val (𝓝[>] s) (𝓝 (v.2.val s)) :=
    v.2.property.isRightContinuous s
  have h1 : ∀ᶠ s in 𝓝[>] t, (v.2.val s).1 < δ ∨ (v.2.val s).2 < δ := by
    rcases hs with h | h
    · filter_upwards [((continuous_fst.tendsto _).comp (hc t)).eventually_lt_const h] with s hs
      exact .inl hs
    · filter_upwards [((continuous_snd.tendsto _).comp (hc t)).eventually_lt_const h] with s hs
      exact .inr hs
  have h2 : ∀ᶠ s in 𝓝[>] r, η < ‖v.2.val s‖ := (hc r).norm.eventually_const_lt hb
  obtain ⟨u, hu, hu'⟩ := right_interval h1
  obtain ⟨x, hx, hx'⟩ := right_interval h2
  obtain ⟨y, hy1, hy2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hrv
  have hry : r < y := ENNReal.coe_lt_coe.1 hy1
  have fin {i j : ℕ} (hij : dq i ≤ dq j) (hi : t < dq i) (hi' : dq i < u) (hj : r < dq j)
      (hj' : dq j < min x (min y T)) : v ∈ cornerHit (riseSet T δ η) (range dq) := by
    obtain ⟨a, b, c⟩ := by simpa only [lt_min_iff] using hj'
    refine ⟨dq j, ⟨j, rfl⟩, (ENNReal.coe_lt_coe.2 b).trans hy2, c, ?_, i, hij, ?_⟩
    · simpa only [stoppedPrefix, min_self] using hx' _ hj a
    · simpa only [stoppedPrefix, min_eq_left hij] using hu' _ hi hi'
  rcases htr.lt_or_eq with h | rfl
  · obtain ⟨i, hi, hi'⟩ := exists_dq (lt_min hu h)
    obtain ⟨j, hj, hj'⟩ := exists_dq (lt_min hx (lt_min hry hrT))
    exact fin ((hi'.trans_le (min_le_right _ _)).trans hj).le hi
      (hi'.trans_le (min_le_left _ _)) hj hj'
  · obtain ⟨j, hj, hj'⟩ := exists_dq (lt_min hu (lt_min hx (lt_min hry hrT)))
    exact fin le_rfl hj (hj'.trans_le (min_le_left _ _)) hj (hj'.trans_le (min_le_right _ _))

theorem cornerH_le {y : ℝ × ℝ} {η : ℝ} (hη : 0 < η) (h : η < ‖y‖) :
    cornerH y ≤ 1 / η ^ 2 := by
  unfold cornerH
  split_ifs with hy
  · have hy1 : 0 < y.1 := hy.1
    have hy2 : 0 < y.2 := hy.2
    have hle : ‖y‖ ≤ y.1 + y.2 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy1, abs_of_pos hy2]
      exact max_le (by linarith) (by linarith)
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hη.le (h.le.trans hle) 2)
  · positivity

theorem rise_le {z₀ z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) {T : ℝ≥0} {δ η ρ : ℝ}
    (hη : 0 < η) (hδ : δ ≤ ρ / 2) (h1 : |z.1 - z₀.1| ≤ ρ / 2) (h2 : |z.2 - z₀.2| ≤ ρ / 2) :
    cornerLaw z (rise T δ η) ≤
      ENNReal.ofReal ((z.1 + z.2) ^ 2 * (1 / η ^ 2)) * rawCauchyLaw (near T z₀ ρ) := by
  letI := P149.L5_1_of.1.1
  refine (measure_mono (rise_subset T δ η)).trans ((maximal_range
    (P149.L5_1_of.2 z hz).1 (measurableSet_riseSet T δ η)
    (C := ENNReal.ofReal ((z.1 + z.2) ^ 2 * (1 / η ^ 2))) ?_ dq).trans ?_)
  · intro t f hf
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (cornerH_le hη hf.2.1) (sq_nonneg _))
  · gcongr
    rintro w ⟨t, -, hex, hT, -, i, hi, hs⟩
    have hq : 0 < z.1 + (w.val (dq i)).1 ∧ 0 < z.2 + (w.val (dq i)).2 :=
      mem_quadrant_before_exit ((ENNReal.coe_le_coe.2 hi).trans_lt hex)
    simp only [stoppedPrefix, min_eq_left hi] at hs
    rw [abs_le] at h1 h2
    refine ⟨i, hi.trans hT.le, hs.imp (fun h => ?_) fun h => ?_⟩
    · change z.1 + (w.val (dq i)).1 < δ at h
      rw [abs_lt]
      constructor <;> linarith [hq.1]
    · change z.2 + (w.val (dq i)).2 < δ at h
      rw [abs_lt]
      constructor <;> linarith [hq.2]

/-- Uniformly along converging starts, large values after a near visit are unlikely. -/
theorem rise_small {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) {zn : ℕ → ℝ × ℝ}
    (hzn : ∀ n, zn n ∈ positiveQuadrant) (hlim : Tendsto zn atTop (𝓝 z)) (T : ℝ≥0)
    {η : ℝ} (hη : 0 < η) {θ : ℝ≥0∞} (hθ : θ ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, cornerLaw (zn n) (rise T (ρ / 2) η) ≤ θ := by
  let C : ℝ≥0∞ := ENNReal.ofReal ((z.1 + z.2 + 1) ^ 2 * (1 / η ^ 2))
  obtain ⟨ρ, hρ, hs⟩ := near_small P149.L5_1_of.1 hz T
    (θ := θ / C) (ENNReal.div_ne_zero.2 ⟨hθ, ENNReal.ofReal_ne_top⟩)
  refine ⟨ρ, hρ, ?_⟩
  have h1 : Tendsto (fun n => (zn n).1) atTop (𝓝 z.1) := (continuous_fst.tendsto z).comp hlim
  have h2 : Tendsto (fun n => (zn n).2) atTop (𝓝 z.2) := (continuous_snd.tendsto z).comp hlim
  filter_upwards [Metric.tendsto_nhds.1 h1 _ (half_pos hρ),
    Metric.tendsto_nhds.1 h2 _ (half_pos hρ),
    (h1.add h2).eventually_lt_const (lt_add_one (z.1 + z.2))] with n a b c
  rw [Real.dist_eq] at a b
  refine (rise_le (hzn n) hη le_rfl a.le b.le).trans ?_
  calc _ ≤ C * (θ / C) := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hs
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (add_pos (hzn n).1 (hzn n).2).le c.le 2) (by positivity)
    _ ≤ θ := ENNReal.mul_div_le

end CriticalFK.P751
