import CriticalFK.S04Statements1

/-! P91, part A: the length coordinate of one measure on the circle. `cdf` is the normalized length of the
initial arc; the label is the inverse of it (`label_cdf`). -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical

namespace CriticalFK.P91
open CriticalFK.S04

/-! ## The circle -/

theorem circle_ne {x : ℂ} (hx : x ∈ boundaryCircle) : x ≠ 0 := by
  rintro rfl; simp [boundaryCircle] at hx

theorem circleFrom_mem {x : ℂ} (hx : x ∈ boundaryCircle) (u : ℝ) : circleFrom x u ∈ boundaryCircle := by
  have h : ‖x‖ = 1 := hx
  show ‖x * _‖ = 1
  rw [norm_mul, h, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem circleFrom_zero (x : ℂ) : circleFrom x 0 = x := by simp [circleFrom]

theorem circleFrom_one (x : ℂ) : circleFrom x 1 = x := by
  simp only [circleFrom, mul_one]
  push_cast
  rw [Complex.exp_two_pi_mul_I, mul_one]

theorem continuous_circleFrom (x : ℂ) : Continuous (circleFrom x) := by
  unfold circleFrom; fun_prop

theorem turn_mem (x z : ℂ) : turn x z ∈ Ico (0 : ℝ) 1 := by
  have h2 : 0 < 2 * Real.pi := by positivity
  have h3 := Complex.arg_le_pi (z / x)
  have h4 := Complex.neg_pi_lt_arg (z / x)
  unfold turn
  split_ifs with h
  · exact ⟨div_nonneg h h2.le, (div_lt_one h2).2 (by linarith [Real.pi_pos])⟩
  · have h5 : (z / x).arg / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (not_le.1 h) h2
    have h6 : -1 < (z / x).arg / (2 * Real.pi) := by rw [lt_div_iff₀ h2]; linarith [Real.pi_pos]
    exact ⟨by linarith, by linarith⟩

theorem circleFrom_turn {x z : ℂ} (hx : x ∈ boundaryCircle) (hz : z ∈ boundaryCircle) : circleFrom x (turn x z) = z := by
  have hx0 := circle_ne hx
  have h1 : ‖x‖ = 1 := hx
  have h2 : ‖z‖ = 1 := hz
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have e : Complex.exp ((z / x).arg * Complex.I) = z / x := by
    have := Complex.norm_mul_exp_arg_mul_I (z / x)
    rwa [norm_div, h1, h2, div_one, Complex.ofReal_one, one_mul] at this
  have : Complex.exp ((2 * Real.pi * turn x z : ℝ) * Complex.I) = z / x := by
    unfold turn
    split_ifs
    · rw [mul_div_cancel₀ _ hp, e]
    · rw [mul_add, mul_div_cancel₀ _ hp, mul_one]
      push_cast
      rw [add_mul, Complex.exp_add, e, Complex.exp_two_pi_mul_I, mul_one]
  rw [circleFrom, this, mul_div_cancel₀ _ hx0]

theorem circleFrom_inj {x : ℂ} (hx : x ∈ boundaryCircle) {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (hv : v ∈ Ico (0 : ℝ) 1)
    (h : circleFrom x u = circleFrom x v) : u = v := by
  have h1 := mul_left_cancel₀ (circle_ne hx) h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 : ((2 * Real.pi * u : ℝ) : ℂ) = ((2 * Real.pi * v + n * (2 * Real.pi) : ℝ) : ℂ) := by
    have := Complex.I_ne_zero
    apply mul_right_cancel₀ this
    rw [hn]; push_cast; ring
  have h3 := Complex.ofReal_injective h2
  have h4 : u = v + n := by
    have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hp; linarith
  have h5 : (n : ℝ) < 1 := by linarith [hu.2, hv.1]
  have h6 : (-1 : ℝ) < n := by linarith [hu.1, hv.2]
  have h7 : n < 1 := by exact_mod_cast h5
  have h8 : -1 < n := by exact_mod_cast h6
  have : n = 0 := by omega
  rw [h4, this]; simp

theorem turn_circleFrom {x : ℂ} (hx : x ∈ boundaryCircle) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : turn x (circleFrom x u) = u :=
  circleFrom_inj hx (turn_mem _ _) hu (circleFrom_turn hx (circleFrom_mem hx u))

theorem measurable_turn : Measurable fun p : ℂ × ℂ => turn p.1 p.2 := by
  unfold turn
  have h : Measurable fun p : ℂ × ℂ => (p.2 / p.1).arg := Complex.measurable_arg.comp (measurable_snd.div measurable_fst)
  exact Measurable.ite (measurableSet_le measurable_const h) (h.div_const _) ((h.div_const _).add_const _)

theorem measurable_turn_right (x : ℂ) : Measurable (turn x) := measurable_turn.comp (measurable_const.prodMk measurable_id)

theorem measurableSet_circle : MeasurableSet boundaryCircle := (isClosed_eq continuous_norm continuous_const).measurableSet

theorem measurableSet_arc (x : ℂ) (u : ℝ) : MeasurableSet (initialArc x u) :=
  measurableSet_circle.inter (measurable_turn_right x measurableSet_Iio)

theorem arc_mono (x : ℂ) {u v : ℝ} (h : u ≤ v) : initialArc x u ⊆ initialArc x v := fun _ hz => ⟨hz.1, hz.2.trans_le h⟩

theorem arc_zero (x : ℂ) : initialArc x 0 = ∅ := by
  ext z; exact ⟨fun h => absurd h.2 (not_lt.2 (turn_mem x z).1), fun h => h.elim⟩

theorem arc_one (x : ℂ) : initialArc x 1 = boundaryCircle := by
  ext z; exact ⟨fun h => h.1, fun h => ⟨h, (turn_mem x z).2⟩⟩

/-! ## The normalized length of the initial arc -/

variable {ν : Measure ℂ} {s : ℝ} {x : ℂ}

theorem CircleLength.finite (H : CircleLength ν s) : IsFiniteMeasure ν := ⟨by rw [H.2.1]; exact ENNReal.ofReal_lt_top⟩

def cdf (ν : Measure ℂ) (s : ℝ) (x : ℂ) (u : ℝ) : ℝ := (ν (initialArc x u)).toReal / s

theorem arc_eq (hs : 0 < s) (H : CircleLength ν s) (x : ℂ) (u : ℝ) : ν (initialArc x u) = ENNReal.ofReal (cdf ν s x u * s) := by
  have := CircleLength.finite H
  rw [cdf, div_mul_cancel₀ _ hs.ne', ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem circle_mass (H : CircleLength ν s) : ν boundaryCircle = ENNReal.ofReal s := by
  rw [← H.2.1]; exact measure_eq_measure_of_null_sdiff (subset_univ _) (by simpa [← compl_eq_univ_sdiff] using H.1)

theorem cdf_zero : cdf ν s x 0 = 0 := by simp [cdf, arc_zero]

theorem cdf_one (hs : 0 < s) (H : CircleLength ν s) : cdf ν s x 1 = 1 := by
  rw [cdf, arc_one, circle_mass H, ENNReal.toReal_ofReal hs.le, div_self hs.ne']

theorem cdf_mono (hs : 0 < s) (H : CircleLength ν s) : Monotone (cdf ν s x) := fun _ _ h => by
  have := CircleLength.finite H
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (arc_mono x h))) hs.le

/-- An arc between two parameters has positive length. -/
theorem cdf_strict (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) : StrictMonoOn (cdf ν s x) (Icc 0 1) := by
  have := CircleLength.finite H
  intro a ha b hb hab
  set K := circleFrom x '' (Icc 0 a ∪ Icc b 1) with hK
  have hKc : IsClosed K := ((isCompact_Icc.union isCompact_Icc).image (continuous_circleFrom x)).isClosed
  have hm : (a + b) / 2 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [ha.1, hb.1], by linarith [hb.2]⟩
  have hp : circleFrom x ((a + b) / 2) ∈ Kᶜ := by
    rintro ⟨v, hv, e⟩
    rcases hv with hv | hv
    · have := circleFrom_inj hx ⟨hv.1, by linarith [hv.2, hb.2]⟩ hm e
      linarith [hv.2]
    · rcases hv.2.lt_or_eq with h1 | h1
      · have := circleFrom_inj hx ⟨by linarith [hv.1, ha.1], h1⟩ hm e
        linarith [hv.1]
      · rw [h1, circleFrom_one, ← circleFrom_zero x] at e
        have := circleFrom_inj (x := circleFrom x 0) (circleFrom_mem hx 0) (u := 0) (by simp) hm (by
          rw [circleFrom_zero, circleFrom_zero]; rw [circleFrom_zero] at e; exact e)
        linarith [ha.1]
  have h0 := H.2.2.2 _ hKc.isOpen_compl ⟨_, hp, circleFrom_mem hx _⟩
  have h1 : Kᶜ ⊆ (initialArc x b \ initialArc x a) ∪ boundaryCircleᶜ := by
    intro z hz
    by_cases hzc : z ∈ boundaryCircle
    · refine Or.inl ?_
      have ht := turn_mem x z
      have e := circleFrom_turn hx hzc
      refine ⟨⟨hzc, ?_⟩, fun h2 => hz ⟨_, Or.inl ⟨ht.1, h2.2.le⟩, e⟩⟩
      by_contra h2
      exact hz ⟨_, Or.inr ⟨not_lt.1 h2, ht.2.le⟩, e⟩
    · exact Or.inr hzc
  have h2 : 0 < ν (initialArc x b \ initialArc x a) := by
    refine h0.trans_le ((measure_mono h1).trans ((measure_union_le _ _).trans ?_))
    rw [H.1, add_zero]
  rw [measure_sdiff (arc_mono x hab.le) (measurableSet_arc x a).nullMeasurableSet (measure_ne_top _ _), tsub_pos_iff_lt] at h2
  exact div_lt_div_of_pos_right (ENNReal.toReal_strict_mono (measure_ne_top _ _) h2) hs

/-- The law of the turn. -/
theorem map_turn_noAtom (H : CircleLength ν s) (hx : x ∈ boundaryCircle) (u : ℝ) : ν.map (turn x) {u} = 0 := by
  rw [Measure.map_apply (measurable_turn_right x) (measurableSet_singleton u)]
  refine measure_mono_null (t := {circleFrom x u} ∪ boundaryCircleᶜ) (fun z hz => ?_) (measure_union_null (H.2.2.1 _) H.1)
  by_cases hzc : z ∈ boundaryCircle
  · refine Or.inl ?_
    have hz : turn x z = u := hz
    rw [mem_singleton_iff, ← hz, circleFrom_turn hx hzc]
  · exact Or.inr hzc

theorem arc_map (H : CircleLength ν s) (x : ℂ) (u : ℝ) : ν (initialArc x u) = ν.map (turn x) (Iio u) := by
  rw [Measure.map_apply (measurable_turn_right x) measurableSet_Iio]
  refine measure_eq_measure_of_null_sdiff (fun z hz => hz.2) (measure_mono_null (fun z hz => ?_) H.1)
  exact fun h => hz.2 ⟨h, hz.1⟩

theorem cdf_cont (_ : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) : Continuous (cdf ν s x) := by
  have := CircleLength.finite H
  have hna : NullSingletonClass (ν.map (turn x)) := ⟨map_turn_noAtom H hx⟩
  have : IsFiniteMeasure (ν.map (turn x)) := Measure.isFiniteMeasure_map ν _
  refine Continuous.div_const ?_ s
  rw [continuous_iff_continuousAt]
  intro u
  have e : (fun u => (ν (initialArc x u)).toReal) = fun u => (ν.map (turn x) (Iio u)).toReal := funext fun u => by rw [arc_map H]
  rw [e]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · by_cases ha0 : a < 0
    · exact Eventually.of_forall fun v => ha0.trans_le ENNReal.toReal_nonneg
    have ha' : ENNReal.ofReal a < ν.map (turn x) (Iio u) := (ENNReal.ofReal_lt_iff_lt_toReal (not_lt.1 ha0) (measure_ne_top _ _)).2 ha
    have h1 : ⋃ n : ℕ, Iio (u - 1 / (n + 1)) = Iio u := by
      ext v
      simp only [mem_iUnion, mem_Iio]
      refine ⟨fun ⟨n, hn⟩ => hn.trans (by have : (0 : ℝ) < 1 / (n + 1) := by positivity
                                          linarith), fun hv => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hv)
      exact ⟨n, by linarith⟩
    have h2 := tendsto_measure_iUnion_atTop (μ := ν.map (turn x)) (s := fun n : ℕ => Iio (u - 1 / ((n : ℝ) + 1)))
      (fun i j hij => Iio_subset_Iio (sub_le_sub_left (Nat.one_div_le_one_div hij) u))
    rw [h1] at h2
    obtain ⟨n, hn⟩ := (h2.eventually (lt_mem_nhds ha')).exists
    have hpos : u - 1 / ((n : ℝ) + 1) < u := by have : (0 : ℝ) < 1 / (n + 1) := by positivity
                                                linarith
    filter_upwards [lt_mem_nhds hpos] with v hv
    exact (ENNReal.ofReal_lt_iff_lt_toReal (not_lt.1 ha0) (measure_ne_top _ _)).1
      (hn.trans_le (measure_mono (Iio_subset_Iio hv.le)))
  · have ha1 : (ν.map (turn x) (Iic u)).toReal < a := by
      rwa [← Iio_union_right, measure_union (by simp) (measurableSet_singleton u), map_turn_noAtom H hx, add_zero]
    have h1 : ⋂ n : ℕ, Iio (u + 1 / (n + 1)) = Iic u := by
      ext v
      simp only [mem_iInter, mem_Iio, mem_Iic]
      refine ⟨fun h => le_of_forall_pos_lt_add fun ε hε => ?_, fun hv n => by
        have : (0 : ℝ) < 1 / (n + 1) := by positivity
        linarith⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact (h n).trans (by linarith)
    have h2 := tendsto_measure_iInter_atTop (μ := ν.map (turn x)) (s := fun n : ℕ => Iio (u + 1 / ((n : ℝ) + 1)))
      (fun n => measurableSet_Iio.nullMeasurableSet)
      (fun i j hij => Iio_subset_Iio (add_le_add_right (Nat.one_div_le_one_div hij) u)) ⟨0, measure_ne_top _ _⟩
    rw [h1] at h2
    obtain ⟨n, hn⟩ := (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h2).eventually (gt_mem_nhds ha1)).exists
    have hpos : u < u + 1 / ((n : ℝ) + 1) := by have : (0 : ℝ) < 1 / (n + 1) := by positivity
                                                linarith
    filter_upwards [gt_mem_nhds hpos] with v hv
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iio_subset_Iio hv.le))).trans_lt hn

theorem cdf_mem (hs : 0 < s) (H : CircleLength ν s) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : cdf ν s x u ∈ Icc (0 : ℝ) 1 :=
  ⟨cdf_zero (ν := ν) (s := s) (x := x) ▸ cdf_mono hs H hu.1, (cdf_mono hs H hu.2).trans_eq (cdf_one hs H)⟩

theorem cdf_surj (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ u ∈ Icc (0 : ℝ) 1, cdf ν s x u = t := by
  have := intermediate_value_Icc zero_le_one (cdf_cont hs H hx).continuousOn
  rw [cdf_zero, cdf_one hs H] at this
  exact this ht

/-! ## The label -/

theorem label_add_one (ν : Measure ℂ) (x : ℂ) (t : ℝ) : boundaryLabel ν x (t + 1) = boundaryLabel ν x t := by
  unfold boundaryLabel; rw [Int.fract_add_one]

/-- **The label is the inverse of the normalized length.** -/
theorem label_cdf (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    boundaryLabel ν x (cdf ν s x u) = circleFrom x u := by
  have key : ∀ v ∈ Ico (0 : ℝ) 1, boundaryLabel ν x (cdf ν s x v) = circleFrom x v := by
    intro v hv
    have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.le⟩
    have h1 : cdf ν s x v < 1 := (cdf_strict hs H hx hv' (right_mem_Icc.2 zero_le_one) hv.2).trans_eq (cdf_one hs H)
    have h2 := (cdf_mem (x := x) hs H hv').1
    unfold boundaryLabel
    rw [Int.fract_eq_self.2 ⟨h2, h1⟩]
    have e : {u : ℝ | u ∈ Icc 0 1 ∧ ENNReal.ofReal (cdf ν s x v) * ν univ ≤ ν (initialArc x u)} = Icc v 1 := by
      ext w
      rw [mem_ofPred_eq, H.2.1, ← ENNReal.ofReal_mul h2, arc_eq hs H]
      refine ⟨fun ⟨h3, h4⟩ => ⟨?_, h3.2⟩, fun h3 => ⟨⟨hv.1.trans h3.1, h3.2⟩, ?_⟩⟩
      · rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (cdf_mem hs H h3).1 hs.le), mul_le_mul_iff_left₀ hs] at h4
        exact (cdf_strict hs H hx).le_iff_le hv' h3 |>.1 h4
      · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (cdf_mono hs H h3.1) hs.le)
    rw [e, csInf_Icc hv.2.le]
  rcases hu.2.lt_or_eq with h | h
  · exact key u ⟨hu.1, h⟩
  · have h0 := key 0 (by simp)
    have h1 := label_add_one ν x 0
    rw [cdf_zero, circleFrom_zero] at h0
    rw [zero_add] at h1
    rw [h, cdf_one hs H, circleFrom_one, h1, h0]

theorem label_fract (ν : Measure ℂ) (x : ℂ) (t : ℝ) : boundaryLabel ν x (Int.fract t) = boundaryLabel ν x t := by
  unfold boundaryLabel; rw [Int.fract_fract]

theorem label_mem (ν : Measure ℂ) (hx : x ∈ boundaryCircle) (t : ℝ) : boundaryLabel ν x t ∈ boundaryCircle :=
  circleFrom_mem hx _

theorem label_cont (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) : Continuous (boundaryLabel ν x) := by
  have h1 : ContinuousOn (boundaryLabel ν x) (Icc 0 1) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨cdf ν s x '' (circleFrom x ⁻¹' C ∩ Icc 0 1), ?_, ?_⟩
    · exact (((isCompact_Icc.inter_left (hC.preimage (continuous_circleFrom x)))).image (cdf_cont hs H hx)).isClosed
    · ext t
      constructor
      · rintro ⟨h2, h3⟩
        obtain ⟨u, hu, rfl⟩ := cdf_surj hs H hx h3
        refine ⟨⟨u, ⟨?_, hu⟩, rfl⟩, h3⟩
        rwa [mem_preimage, label_cdf hs H hx hu] at h2
      · rintro ⟨⟨u, ⟨h2, hu⟩, rfl⟩, h3⟩
        refine ⟨?_, h3⟩
        rwa [mem_preimage, label_cdf hs H hx hu]
  have h2 : boundaryLabel ν x 0 = boundaryLabel ν x 1 := by simpa using (label_add_one ν x 0).symm
  have h3 := h1.comp_fract'' h2
  convert h3 using 1
  funext t
  exact (label_fract ν x t).symm

theorem turn_label (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    cdf ν s x (turn x (boundaryLabel ν x t)) = t := by
  obtain ⟨u, hu, rfl⟩ := cdf_surj hs H hx ⟨ht.1, ht.2.le⟩
  have h1 : u < 1 := by
    by_contra h
    rw [le_antisymm hu.2 (not_lt.1 h), cdf_one hs H] at ht
    exact lt_irrefl _ ht.2
  rw [label_cdf hs H hx hu, turn_circleFrom hx ⟨hu.1, h1⟩]

theorem label_cdf_turn (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) {z : ℂ} (hz : z ∈ boundaryCircle) :
    boundaryLabel ν x (cdf ν s x (turn x z)) = z := by
  rw [label_cdf hs H hx ⟨(turn_mem x z).1, (turn_mem x z).2.le⟩, circleFrom_turn hx hz]

end CriticalFK.P91
