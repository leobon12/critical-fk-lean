import CriticalFK.P91Circle
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! P184, part 1. Boundary labels are quantiles of the length on the circle. Weakly
converging measures with converging base points: the labels converge at every level which
is not the level of a gap, if the limit has no atoms; an atom of the limit catches a whole
interval of levels along a subsequence. No full support and no total length is assumed. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P184
open CriticalFK.S04 CriticalFK.P91

/-- Length of the initial arc. -/
def arcF (ν : FiniteMeasure ℂ) (x : ℂ) (u : ℝ) : ℝ := ((ν : Measure ℂ) (initialArc x u)).toReal
/-- Total length. -/
def tot (ν : FiniteMeasure ℂ) : ℝ := ((ν : Measure ℂ) univ).toReal
/-- The angle of a label. -/
def angle (ν : FiniteMeasure ℂ) (x : ℂ) (t : ℝ) : ℝ :=
  sInf {u : ℝ | u ∈ Icc 0 1 ∧
    ENNReal.ofReal (Int.fract t) * (ν : Measure ℂ) univ ≤ (ν : Measure ℂ) (initialArc x u)}

theorem label_eq (ν : FiniteMeasure ℂ) (x : ℂ) (t : ℝ) :
    boundaryLabel ν x t = circleFrom x (angle ν x t) := rfl

variable {ν : FiniteMeasure ℂ} {x : ℂ} {t : ℝ}

theorem arcF_mono (ν : FiniteMeasure ℂ) (x : ℂ) : Monotone (arcF ν x) := fun _ _ h =>
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (arc_mono x h))

theorem level_iff (ht : t ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    ENNReal.ofReal (Int.fract t) * (ν : Measure ℂ) univ ≤ (ν : Measure ℂ) (initialArc x u) ↔
      t * tot ν ≤ arcF ν x u := by
  rw [Int.fract_eq_self.2 ⟨ht.1.le, ht.2⟩, tot, arcF,
    ← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (measure_ne_top _ _), ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.1.le]

theorem arcF_one (h0 : (ν : Measure ℂ) boundaryCircleᶜ = 0) : arcF ν x 1 = tot ν := by
  rw [arcF, arc_one, tot, ← measure_add_measure_compl measurableSet_circle, h0, add_zero]

theorem angle_le (ht : t ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : t * tot ν ≤ arcF ν x u) : angle ν x t ≤ u :=
  csInf_le ⟨0, fun _ hv => hv.1.1⟩ ⟨hu, (level_iff ht u).2 h⟩

theorem le_angle (h0 : (ν : Measure ℂ) boundaryCircleᶜ = 0) (ht : t ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (h : arcF ν x u < t * tot ν) : u ≤ angle ν x t := by
  refine le_csInf ⟨1, ⟨zero_le_one, le_rfl⟩, (level_iff ht 1).2 ?_⟩ fun v hv => ?_
  · rw [arcF_one h0]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg ht.2.le
  · by_contra hlt
    exact absurd (((level_iff ht v).1 hv.2).trans (arcF_mono ν x (not_le.1 hlt).le)) (not_le.2 h)

theorem angle_mem (h0 : (ν : Measure ℂ) boundaryCircleᶜ = 0) (ht : t ∈ Ioo (0 : ℝ) 1) :
    angle ν x t ∈ Icc (0 : ℝ) 1 := by
  have h1 : t * tot ν ≤ arcF ν x 1 := by
    rw [arcF_one h0]; exact mul_le_of_le_one_left ENNReal.toReal_nonneg ht.2.le
  exact ⟨le_csInf ⟨1, ⟨zero_le_one, le_rfl⟩, (level_iff ht 1).2 h1⟩ fun v hv => hv.1.1,
    angle_le ht ⟨zero_le_one, le_rfl⟩ h1⟩

theorem level_nonempty (h0 : (ν : Measure ℂ) boundaryCircleᶜ = 0) (ht : t ∈ Ioo (0 : ℝ) 1) :
    {u : ℝ | u ∈ Icc 0 1 ∧ ENNReal.ofReal (Int.fract t) * (ν : Measure ℂ) univ ≤
      (ν : Measure ℂ) (initialArc x u)}.Nonempty :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, (level_iff ht 1).2 (by
    rw [arcF_one h0]; exact mul_le_of_le_one_left ENNReal.toReal_nonneg ht.2.le)⟩

/-- Labels are continuous from below in the level. -/
theorem label_left (h0 : (ν : Measure ℂ) boundaryCircleᶜ = 0) (hM : 0 < tot ν)
    (ht : t ∈ Ioo (0 : ℝ) 1) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t)) (hle : ∀ n, s n ≤ t) :
    Tendsto (fun n => boundaryLabel ν x (s n)) atTop (𝓝 (boundaryLabel ν x t)) := by
  have hev : ∀ᶠ n in atTop, s n ∈ Ioo (0 : ℝ) 1 := hs.eventually (isOpen_Ioo.mem_nhds ht)
  refine ((continuous_circleFrom x).tendsto _).comp (?_ : Tendsto (fun n => angle ν x (s n)) _ _)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨c, hac, hc⟩ := exists_between ha
    have hc1 : arcF ν x c < t * tot ν := by
      by_contra h
      rcases lt_or_ge c 0 with h1 | h1
      · have : arcF ν x c ≤ 0 := (arcF_mono ν x h1.le).trans_eq (by simp [arcF, arc_zero])
        exact absurd (this.trans_lt (mul_pos ht.1 hM)) h
      · exact absurd (angle_le ht ⟨h1, hc.le.trans (angle_mem h0 ht).2⟩ (not_lt.1 h)) (not_le.2 hc)
    filter_upwards [hev, (hs.mul_const (tot ν)).eventually (lt_mem_nhds hc1)] with n h1 h2
    exact hac.trans_le (le_angle h0 h1 h2)
  · filter_upwards [hev] with n h1
    have hne : {u : ℝ | u ∈ Icc 0 1 ∧ ENNReal.ofReal (Int.fract t) * (ν : Measure ℂ) univ ≤
        (ν : Measure ℂ) (initialArc x u)}.Nonempty := level_nonempty h0 ht
    obtain ⟨u, hu, hua⟩ := exists_lt_of_csInf_lt hne ha
    exact (angle_le h1 hu.1 ((mul_le_mul_of_nonneg_right (hle n) ENNReal.toReal_nonneg).trans
      ((level_iff ht u).1 hu.2))).trans_lt hua

/-! ## Weak convergence with a moving base point -/

/-- Closed arc of angles in `[a,b]`, seen from the base point. -/
def closedArc (x : ℂ) (a b : ℝ) : Set ℂ :=
  {z | z * (starRingEnd ℂ) x ∈ circleFrom 1 '' Icc a b}

theorem mul_conj {z : ℂ} (hx : x ∈ boundaryCircle) (u : ℝ) (hz : z = circleFrom x u) :
    z * (starRingEnd ℂ) x = circleFrom 1 u := by
  have h1 : x * (starRingEnd ℂ) x = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖x‖ = 1 from hx]; simp
  rw [hz, circleFrom, circleFrom, mul_right_comm, h1]

theorem of_mul_conj {z : ℂ} (hx : x ∈ boundaryCircle) {u : ℝ}
    (h : z * (starRingEnd ℂ) x = circleFrom 1 u) : z = circleFrom x u := by
  have h1 : (starRingEnd ℂ) x * x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖x‖ = 1 from hx]; simp
  calc z = z * ((starRingEnd ℂ) x * x) := by rw [h1, mul_one]
    _ = circleFrom 1 u * x := by rw [← mul_assoc, h]
    _ = _ := by rw [circleFrom, circleFrom]; ring

variable {νn : ℕ → FiniteMeasure ℂ} {xn : ℕ → ℂ}

/-- Upper semicontinuity on closed arcs with moving base points. -/
theorem closedArc_lt (hν : Tendsto νn atTop (𝓝 ν)) (hx : Tendsto xn atTop (𝓝 x))
    (hn0 : ∀ n, (νn n : Measure ℂ) boundaryCircleᶜ = 0) (a b : ℝ) {r : ℝ}
    (h : ((ν : Measure ℂ) (closedArc x a b)).toReal < r) :
    ∀ᶠ n in atTop, ((νn n : Measure ℂ) (closedArc (xn n) a b)).toReal < r := by
  let m : ℂ → ℂ → ℂ := fun y z => z * (starRingEnd ℂ) y
  have hm : ∀ y, Continuous (m y) := fun y => by fun_prop
  have hK : IsClosed (circleFrom 1 '' Icc a b) :=
    (isCompact_Icc.image (continuous_circleFrom 1)).isClosed
  have hval : ∀ (μ : FiniteMeasure ℂ) (y : ℂ), ((μ.map (m y) : FiniteMeasure ℂ) : Measure ℂ)
      (circleFrom 1 '' Icc a b) = (μ : Measure ℂ) (closedArc y a b) := fun μ y => by
    rw [FiniteMeasure.toMeasure_map, Measure.map_apply (hm y).measurable hK.measurableSet]; rfl
  have h1 : Tendsto (fun n => (νn n).map (m (xn n))) atTop (𝓝 (ν.map (m x))) := by
    rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have e : ∀ (μ : FiniteMeasure ℂ) y, ∫ z, f z ∂((μ.map (m y) : FiniteMeasure ℂ) : Measure ℂ) =
        ∫ z, f (m y z) ∂(μ : Measure ℂ) := fun μ y => by
      rw [FiniteMeasure.toMeasure_map, integral_map (hm y).aemeasurable
        f.continuous.aestronglyMeasurable]
    simp only [e]
    have h2 : Tendsto (fun n => ∫ z, f (m x z) ∂(νn n : Measure ℂ)) atTop
        (𝓝 (∫ z, f (m x z) ∂(ν : Measure ℂ))) :=
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hν) (f.compContinuous ⟨m x, hm x⟩)
    refine h2.congr_dist (Metric.tendsto_atTop'.2 fun ε hε => ?_)
    set δ := ε / (2 * (tot ν + 1)) with hδ
    have hT0 : 0 ≤ tot ν := ENNReal.toReal_nonneg
    have hδ0 : 0 < δ := by positivity
    have hcirc : IsCompact boundaryCircle := by
      have : boundaryCircle = Metric.sphere (0 : ℂ) 1 := by ext z; simp [boundaryCircle]
      rw [this]; exact isCompact_sphere _ _
    have h3 : ∀ᶠ y in 𝓝 x, ∀ z ∈ boundaryCircle, dist (f (m x z)) (f (m y z)) < δ := by
      refine hcirc.eventually_forall_of_forall_eventually fun z _ => ?_
      have hc : Continuous fun p : ℂ × ℂ => dist (f (m x p.2)) (f (m p.1 p.2)) := by
        simp only [m]; fun_prop
      have h0' : dist (f (m x z)) (f (m x z)) < δ := by rw [dist_self]; exact hδ0
      exact (hc.tendsto (x, z)).eventually (gt_mem_nhds h0')
    have h4 : ∀ᶠ n in atTop, tot (νn n) < tot ν + 1 :=
      ((NNReal.continuous_coe.tendsto _).comp
        ((FiniteMeasure.continuous_mass.tendsto ν).comp hν)).eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hx.eventually h3).and h4)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h5, h6⟩ := hN n hn.le
    have hi : ∀ y, Integrable (fun z => f (m y z)) (νn n : Measure ℂ) := fun y =>
      (f.compContinuous ⟨m y, hm y⟩).integrable _
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_eq_norm, ← integral_sub (hi _) (hi _)]
    have h7 : ‖∫ z, (f (m x z) - f (m (xn n) z)) ∂(νn n : Measure ℂ)‖ ≤ δ * tot (νn n) := by
      refine norm_integral_le_of_norm_le_const (measure_mono_null (fun z hz => ?_) (hn0 n))
      intro hzc
      exact hz ((dist_eq_norm _ _).symm.trans_le (h5 z hzc).le)
    refine h7.trans_lt ?_
    have h8 : δ * tot (νn n) ≤ δ * (tot ν + 1) := by gcongr
    have h9 : δ * (tot ν + 1) = ε / 2 := by rw [hδ]; field_simp
    linarith
  have h2 := FiniteMeasure.limsup_measure_closed_le_of_tendsto h1 hK
  have h3 : (ν : Measure ℂ) (closedArc x a b) < ENNReal.ofReal r :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 h
  rw [← hval] at h3
  filter_upwards [eventually_lt_of_limsup_lt (h2.trans_lt h3)] with n hn
  rw [hval] at hn
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hn

theorem tot_tendsto (hν : Tendsto νn atTop (𝓝 ν)) :
    Tendsto (fun n => tot (νn n)) atTop (𝓝 (tot ν)) :=
  (NNReal.continuous_coe.tendsto _).comp ((FiniteMeasure.continuous_mass.tendsto ν).comp hν)

theorem arcF_le (hx : x ∈ boundaryCircle) (a : ℝ) :
    arcF ν x a ≤ ((ν : Measure ℂ) (closedArc x 0 a)).toReal := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun z hz => ?_)
  exact ⟨turn x z, ⟨(turn_mem x z).1, hz.2.le⟩, (mul_conj hx _ (circleFrom_turn hx hz.1).symm).symm⟩

theorem tot_sub_le (h0 : (ν : Measure ℂ) boundaryCircleᶜ = 0) (hx : x ∈ boundaryCircle) (b : ℝ) :
    tot ν - arcF ν x b ≤ ((ν : Measure ℂ) (closedArc x b 1)).toReal := by
  rw [sub_le_iff_le_add, ← arcF_one (x := x) h0, arcF, arcF,
    ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  refine ENNReal.toReal_mono (by simp) ((measure_mono fun z hz => ?_).trans (measure_union_le _ _))
  rcases lt_or_ge (turn x z) b with h | h
  · exact Or.inr ⟨hz.1, h⟩
  · exact Or.inl ⟨turn x z, ⟨h, hz.2.le⟩, (mul_conj hx _ (circleFrom_turn hx hz.1).symm).symm⟩

/-- **Squeeze.** The angles converge as soon as the limit measure leaves room on both sides. -/
theorem angle_tendsto (hν : Tendsto νn atTop (𝓝 ν)) (hx : Tendsto xn atTop (𝓝 x))
    (hn0 : ∀ n, (νn n : Measure ℂ) boundaryCircleᶜ = 0) (hnx : ∀ n, xn n ∈ boundaryCircle)
    (ht : t ∈ Ioo (0 : ℝ) 1) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t)) {u₀ : ℝ}
    (hlo : ∀ a, a < u₀ → 0 ≤ a → ((ν : Measure ℂ) (closedArc x 0 a)).toReal < t * tot ν)
    (hhi : ∀ b, u₀ < b → b ≤ 1 → ((ν : Measure ℂ) (closedArc x b 1)).toReal < tot ν - t * tot ν)
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => angle (νn n) (xn n) (s n)) atTop (𝓝 u₀) := by
  have hev : ∀ᶠ n in atTop, s n ∈ Ioo (0 : ℝ) 1 := hs.eventually (isOpen_Ioo.mem_nhds ht)
  have hT := tot_tendsto hν
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge a 0 with h | h
    · filter_upwards [hev] with n h1 using h.trans_le (angle_mem (hn0 n) h1).1
    obtain ⟨c, hac, hc⟩ := exists_between ha
    obtain ⟨r, hr1, hr2⟩ := exists_between (hlo c hc (h.trans hac.le))
    filter_upwards [hev, closedArc_lt hν hx hn0 0 c hr1, (hs.mul hT).eventually (lt_mem_nhds hr2)]
      with n h1 h2 h3
    exact hac.trans_le (le_angle (hn0 n) h1 ((arcF_le (hnx n) c).trans_lt (h2.trans h3)))
  · rcases lt_or_ge 1 b with h | h
    · filter_upwards [hev] with n h1 using (angle_mem (hn0 n) h1).2.trans_lt h
    obtain ⟨c, hc, hcb⟩ := exists_between hb
    obtain ⟨r, hr1, hr2⟩ := exists_between (hhi c hc (hcb.le.trans h))
    filter_upwards [hev, closedArc_lt hν hx hn0 c 1 hr1,
      (hT.sub (hs.mul hT)).eventually (lt_mem_nhds hr2)] with n h1 h2 h3
    have h4 := (tot_sub_le (hn0 n) (hnx n) c).trans_lt (h2.trans h3)
    exact (angle_le h1 ⟨hu₀.1.trans hc.le, hcb.le.trans h⟩ (by linarith)).trans_lt hcb

theorem circleFrom_tendsto (hx : Tendsto xn atTop (𝓝 x)) {u : ℕ → ℝ} {u₀ : ℝ}
    (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n => circleFrom (xn n) (u n)) atTop (𝓝 (circleFrom x u₀)) := by
  have hc : Continuous fun p : ℂ × ℝ => circleFrom p.1 p.2 := by unfold circleFrom; fun_prop
  exact (hc.tendsto (x, u₀)).comp (hx.prodMk_nhds hu)

/-- Points of a closed arc, on the circle, in terms of the turn. -/
theorem closedArc_turn (hx : x ∈ boundaryCircle) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) {z : ℂ}
    (hz : z ∈ closedArc x a b) : (turn x z ∈ Icc a b ∧ z = circleFrom x (turn x z)) ∨ (z = x ∧ b = 1) := by
  obtain ⟨u, hu, h⟩ := hz
  have h1 := of_mul_conj hx h.symm
  rcases (hu.2.trans hb).lt_or_eq with h2 | h2
  · have : turn x z = u := by rw [h1]; exact turn_circleFrom hx ⟨ha.trans hu.1, h2⟩
    exact Or.inl ⟨this ▸ hu, this ▸ h1⟩
  · rw [h2, circleFrom_one] at h1
    exact Or.inr ⟨h1, le_antisymm hb (h2 ▸ hu.2)⟩

/-- **Labels converge** at the levels which no gap has, if the limit has no atoms. -/
theorem label_tendsto (hν : Tendsto νn atTop (𝓝 ν)) (hx : Tendsto xn atTop (𝓝 x))
    (hn0 : ∀ n, (νn n : Measure ℂ) boundaryCircleᶜ = 0) (hnx : ∀ n, xn n ∈ boundaryCircle)
    (h0 : (ν : Measure ℂ) boundaryCircleᶜ = 0) (hxc : x ∈ boundaryCircle)
    (hat : ∀ z, (ν : Measure ℂ) {z} = 0) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hgap : ∀ r : ℚ, arcF ν x r ≠ t * tot ν) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => boundaryLabel (νn n) (xn n) (s n)) atTop (𝓝 (boundaryLabel ν x t)) := by
  have hm := angle_mem (x := x) h0 ht
  refine circleFrom_tendsto hx (angle_tendsto hν hx hn0 hnx ht hs (fun a ha h1 => ?_)
    (fun b hb h1 => ?_) hm)
  · have h2 : arcF ν x a < t * tot ν := by
      by_contra h
      exact absurd (angle_le ht ⟨h1, ha.le.trans hm.2⟩ (not_lt.1 h)) (not_le.2 ha)
    refine lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top _ _) ?_) h2
    calc (ν : Measure ℂ) (closedArc x 0 a)
        ≤ (ν : Measure ℂ) ((initialArc x a ∪ {circleFrom x a}) ∪ boundaryCircleᶜ) := by
          refine measure_mono fun z hz => ?_
          by_cases hzc : z ∈ boundaryCircle
          swap; · exact Or.inr hzc
          rcases closedArc_turn hxc le_rfl (ha.le.trans hm.2) hz with ⟨h3, h4⟩ | ⟨-, h4⟩
          · rcases h3.2.lt_or_eq with h5 | h5
            · exact Or.inl (Or.inl ⟨hzc, h5⟩)
            · exact Or.inl (Or.inr (h5 ▸ h4))
          · exact absurd (h4 ▸ ha) (not_lt.2 hm.2)
      _ ≤ _ := (measure_union_le _ _).trans (by
          rw [h0, add_zero]; exact (measure_union_le _ _).trans (by rw [hat, add_zero]))
  · obtain ⟨u, hu, hub⟩ := exists_lt_of_csInf_lt (level_nonempty h0 ht) hb
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hub
    have h2 : t * tot ν < arcF ν x b := lt_of_lt_of_le (lt_of_le_of_ne
      (((level_iff ht u).1 hu.2).trans (arcF_mono ν x hr1.le)) (hgap r).symm) (arcF_mono ν x hr2.le)
    have h3 : ((ν : Measure ℂ) (closedArc x b 1)).toReal + arcF ν x b ≤ tot ν := by
      rw [arcF, tot, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
      have h4 : (ν : Measure ℂ) (closedArc x b 1) ≤ (ν : Measure ℂ) (initialArc x b)ᶜ := by
        calc _ ≤ (ν : Measure ℂ) ((initialArc x b)ᶜ ∪ {x}) := by
              refine measure_mono fun z hz => ?_
              rcases closedArc_turn hxc (hm.1.trans hb.le) le_rfl hz with ⟨h3, -⟩ | ⟨h4, -⟩
              · exact Or.inl fun h5 => absurd h5.2 (not_lt.2 h3.1)
              · exact Or.inr h4
          _ ≤ _ := (measure_union_le _ _).trans (by rw [hat, add_zero])
      calc _ ≤ (ν : Measure ℂ) (initialArc x b)ᶜ + (ν : Measure ℂ) (initialArc x b) := by gcongr
        _ = _ := by rw [add_comm, measure_add_measure_compl (measurableSet_arc x b)]
    linarith

/-- An atom of the limit catches an interval of levels, along a subsequence. -/
theorem atom_catches (hν : Tendsto νn atTop (𝓝 ν)) (hx : Tendsto xn atTop (𝓝 x))
    (hn0 : ∀ n, (νn n : Measure ℂ) boundaryCircleᶜ = 0) (hnx : ∀ n, xn n ∈ boundaryCircle)
    (h0 : (ν : Measure ℂ) boundaryCircleᶜ = 0) (hxc : x ∈ boundaryCircle)
    (hat : ∃ z, (ν : Measure ℂ) {z} ≠ 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y, ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ Ioo t₁ t₂ ⊆ Ioo 0 1 ∧
      ∀ t ∈ Ioo t₁ t₂, ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 t) →
        Tendsto (fun k => boundaryLabel (νn (φ k)) (xn (φ k)) (s k)) atTop (𝓝 y) := by
  have hT := tot_tendsto hν
  have hpos : ∀ z, (ν : Measure ℂ) {z} ≠ 0 → 0 < ((ν : Measure ℂ) {z}).toReal := fun z hz =>
    ENNReal.toReal_pos hz (measure_ne_top _ _)
  have hle : ∀ z, ((ν : Measure ℂ) {z}).toReal ≤ tot ν := fun z =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  by_cases hx0 : (ν : Measure ℂ) {x} = 0
  · -- the atom is not at the base point
    obtain ⟨y, hy⟩ := hat
    have hyc : y ∈ boundaryCircle := by
      by_contra h; exact hy (measure_mono_null (singleton_subset_iff.2 h) h0)
    set θ := turn x y
    set a := ((ν : Measure ℂ) {y}).toReal with ha
    have hyθ : circleFrom x θ = y := circleFrom_turn hxc hyc
    have hxy : y ≠ x := by rintro rfl; exact hy hx0
    have hθ : θ ∈ Ico (0 : ℝ) 1 := turn_mem x y
    have ha0 : 0 < a := hpos y hy
    have hM : 0 < tot ν := ha0.trans_le (hle y)
    have hF : arcF ν x θ + a ≤ tot ν := by
      rw [arcF, ha, tot, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← measure_union (disjoint_singleton_right.2 fun h => lt_irrefl _ h.2) (measurableSet_singleton _)]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
    have hF0 : 0 ≤ arcF ν x θ := ENNReal.toReal_nonneg
    have hsub : Ioo (arcF ν x θ / tot ν) ((arcF ν x θ + a) / tot ν) ⊆ Ioo 0 1 :=
      Ioo_subset_Ioo (div_nonneg hF0 hM.le) ((div_le_one hM).2 hF)
    refine ⟨id, strictMono_id, y, arcF ν x θ / tot ν, (arcF ν x θ + a) / tot ν,
      div_lt_div_of_pos_right (by linarith) hM, hsub, fun t ht s hs => ?_⟩
    have h1 := (div_lt_iff₀ hM).1 ht.1
    have h2 := (lt_div_iff₀ hM).1 ht.2
    rw [← hyθ]
    refine circleFrom_tendsto hx (angle_tendsto hν hx hn0 hnx (hsub ht) hs (fun b hb hb0 => ?_)
      (fun b hb hb1 => ?_) ⟨hθ.1, hθ.2.le⟩)
    · refine lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top _ _) ?_) h1
      calc (ν : Measure ℂ) (closedArc x 0 b) ≤ (ν : Measure ℂ) (initialArc x θ ∪ boundaryCircleᶜ) := by
            refine measure_mono fun z hz => ?_
            by_cases hzc : z ∈ boundaryCircle
            swap; · exact Or.inr hzc
            rcases closedArc_turn hxc le_rfl (hb.le.trans hθ.2.le) hz with ⟨h3, -⟩ | ⟨-, h4⟩
            · exact Or.inl ⟨hzc, h3.2.trans_lt hb⟩
            · exact absurd (h4 ▸ hb) (not_lt.2 hθ.2.le)
        _ ≤ _ := (measure_union_le _ _).trans (by rw [h0, add_zero])
    · have h3 : ((ν : Measure ℂ) (closedArc x b 1)).toReal + (arcF ν x θ + a) ≤ tot ν := by
        have h4 : (ν : Measure ℂ) (closedArc x b 1) ≤ (ν : Measure ℂ) (initialArc x θ ∪ {y})ᶜ := by
          calc _ ≤ (ν : Measure ℂ) ((initialArc x θ ∪ {y})ᶜ ∪ {x}) := by
                refine measure_mono fun z hz => ?_
                rcases closedArc_turn hxc (hθ.1.trans hb.le) le_rfl hz with ⟨h3, -⟩ | ⟨h4, -⟩
                · refine Or.inl fun h5 => ?_
                  rcases h5 with h5 | h5
                  · exact absurd (h5.2.trans hb) (not_lt.2 h3.1)
                  · rw [h5] at h3; exact absurd hb (not_lt.2 h3.1)
                · exact Or.inr h4
            _ ≤ _ := (measure_union_le _ _).trans (by rw [hx0, add_zero])
        rw [arcF, ha, tot, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          ← measure_union (disjoint_singleton_right.2 fun h => lt_irrefl _ h.2) (measurableSet_singleton _),
          ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
        calc _ ≤ (ν : Measure ℂ) (initialArc x θ ∪ {y})ᶜ + (ν : Measure ℂ) (initialArc x θ ∪ {y}) := by
              gcongr
          _ = _ := by
              rw [add_comm, measure_add_measure_compl
                ((measurableSet_arc x θ).union (measurableSet_singleton _))]
      linarith
  · -- the atom is at the base point: its mass is seen at one of the two ends
    set a := ((ν : Measure ℂ) {x}).toReal with ha
    have ha0 : 0 < a := hpos x hx0
    have hM : 0 < tot ν := ha0.trans_le (hle x)
    have haM : a / (3 * tot ν) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hle x]
    have haM0 : 0 < a / (3 * tot ν) := by positivity
    by_cases hL : ∀ k : ℕ, ∃ᶠ n in atTop, a / 3 < arcF (νn n) (xn n) (1 / ((k : ℝ) + 3))
    · obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently hL
      refine ⟨φ, hφ, x, 0, a / (3 * tot ν), haM0, Ioo_subset_Ioo le_rfl (by linarith), fun t ht s hs => ?_⟩
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
      have h1 : t * tot ν < a / 3 := by
        have := (lt_div_iff₀ (by positivity : 0 < 3 * tot ν)).1 ht.2; linarith
      have h2 : Tendsto (fun k => angle (νn (φ k)) (xn (φ k)) (s k)) atTop (𝓝 0) := by
        have hev : ∀ᶠ n in atTop, s n ∈ Ioo (0 : ℝ) 1 := hs.eventually (isOpen_Ioo.mem_nhds ht')
        have h3 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 3)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
        · filter_upwards [hev] with k hk using (angle_mem (hn0 _) hk).1
        · filter_upwards [hev, (hs.mul (hT.comp hφ.tendsto_atTop)).eventually (gt_mem_nhds h1)]
            with k hk h4
          refine angle_le hk ⟨by positivity, ?_⟩ (le_of_lt (lt_trans h4 (hP k)))
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have := circleFrom_tendsto (hx.comp hφ.tendsto_atTop) h2
      rwa [circleFrom_zero] at this
    · push Not at hL
      obtain ⟨k₀, hk₀⟩ := hL
      set δ₀ : ℝ := 1 / ((k₀ : ℝ) + 3)
      have hδ₀ : 0 < δ₀ := by positivity
      refine ⟨id, strictMono_id, x, 1 - a / (3 * tot ν), 1, by linarith,
        Ioo_subset_Ioo (by linarith) le_rfl, fun t ht s hs => ?_⟩
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      have h1 : tot ν - t * tot ν < a / 3 := by
        have h2 : 1 - t < a / (3 * tot ν) := by linarith [ht.1]
        have := (lt_div_iff₀ (by positivity : 0 < 3 * tot ν)).1 h2; linarith
      have hev : ∀ᶠ n in atTop, s n ∈ Ioo (0 : ℝ) 1 := hs.eventually (isOpen_Ioo.mem_nhds ht')
      have h2 : Tendsto (fun k => angle (νn k) (xn k) (s k)) atTop (𝓝 1) := by
        refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
        swap
        · filter_upwards [hev] with n h3 using (angle_mem (hn0 n) h3).2.trans_lt hb
        obtain ⟨c, hc1, hc2⟩ := exists_between (max_lt hb (max_lt (sub_lt_self 1 hδ₀) (by norm_num : (1 / 2 : ℝ) < 1)))
        have hbc := (le_max_left _ _).trans_lt hc1
        have hdc := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hc1
        have hhc := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hc1
        have h3 : ((ν : Measure ℂ) (closedArc x (1 - c) c)).toReal < tot ν - 5 / 6 * a := by
          have h4 : ((ν : Measure ℂ) (closedArc x (1 - c) c)).toReal + a ≤ tot ν := by
            rw [ha, tot, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
            refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
            rw [← measure_union _ (measurableSet_singleton _)]
            · exact measure_mono (subset_univ _)
            · refine disjoint_singleton_right.2 fun hz => ?_
              rcases closedArc_turn hxc (by linarith) hc2.le hz with ⟨h5, -⟩ | ⟨-, h5⟩
              · have : turn x x = 0 := by
                  have := turn_circleFrom hxc (left_mem_Ico.2 zero_lt_one)
                  rwa [circleFrom_zero] at this
                rw [this] at h5; linarith [h5.1]
              · linarith
          linarith
        filter_upwards [hev, closedArc_lt hν hx hn0 _ _ h3, hk₀,
          (hT.sub (hs.mul hT)).eventually (gt_mem_nhds h1),
          hT.eventually (lt_mem_nhds (sub_lt_self (tot ν) (by linarith : 0 < a / 6)))] with n h4 h5 h6 h7 h8
        refine hbc.trans_le (le_angle (hn0 n) h4 ?_)
        have h9 : arcF (νn n) (xn n) c ≤ arcF (νn n) (xn n) δ₀ +
            ((νn n : Measure ℂ) (closedArc (xn n) (1 - c) c)).toReal := by
          rw [arcF, arcF, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
          refine ENNReal.toReal_mono (by simp) ((measure_mono fun z hz => ?_).trans (measure_union_le _ _))
          rcases lt_or_ge (turn (xn n) z) δ₀ with h | h
          · exact Or.inl ⟨hz.1, h⟩
          · exact Or.inr ⟨turn (xn n) z, ⟨by linarith, hz.2.le⟩,
              (mul_conj (hnx n) _ (circleFrom_turn (hnx n) hz.1).symm).symm⟩
        linarith
      have := circleFrom_tendsto hx h2
      rwa [circleFrom_one] at this

end CriticalFK.P184
