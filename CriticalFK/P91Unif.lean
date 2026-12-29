import CriticalFK.P91Circle

/-! P91, parts B, C: the label is jointly measurable for finite measures (`measurable_label`), and depends uniformly
continuously on the measure on the set of measures of a fixed length (`label_unif`). -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical

namespace CriticalFK.P91
open CriticalFK.S04

variable {s : ℝ} {x : ℂ}

/-! ## Convergence -/

section Conv
variable {ι : Type*} {l : Filter ι} {νn : ι → FiniteMeasure ℂ} {ν : FiniteMeasure ℂ}

/-- Closed arcs. -/
theorem arc_closed (hs : 0 < s) {μ : Measure ℂ} (H : CircleLength μ s) (hx : x ∈ boundaryCircle) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) : μ (circleFrom x '' Icc a b) = ENNReal.ofReal ((cdf μ s x b - cdf μ s x a) * s) := by
  have := CircleLength.finite H
  have h1 : μ (initialArc x b \ initialArc x a) = ENNReal.ofReal ((cdf μ s x b - cdf μ s x a) * s) := by
    rw [measure_sdiff (arc_mono x hab) (measurableSet_arc x a).nullMeasurableSet (measure_ne_top _ _), arc_eq hs H, arc_eq hs H,
      ← ENNReal.ofReal_sub _ (mul_nonneg (cdf_mem hs H ⟨ha, hab.trans hb⟩).1 hs.le), sub_mul]
  rw [← h1]
  refine (measure_eq_measure_of_null_sdiff (fun z hz => ?_) ?_).symm
  · have ht := circleFrom_turn hx hz.1.1
    refine ⟨turn x z, ⟨?_, hz.1.2.le⟩, ht⟩
    by_contra h
    exact hz.2 ⟨hz.1.1, not_le.1 h⟩
  · refine measure_mono_null (t := {circleFrom x b} ∪ {x}) ?_ (measure_union_null (H.2.2.1 _) (H.2.2.1 _))
    rintro z ⟨⟨u, hu, rfl⟩, h2⟩
    rcases hu.2.lt_or_eq with h | h
    · refine absurd ⟨⟨circleFrom_mem hx u, ?_⟩, fun h3 => ?_⟩ h2
      · rw [turn_circleFrom hx ⟨ha.trans hu.1, h.trans_le hb⟩]; exact h
      · have := h3.2
        rw [turn_circleFrom hx ⟨ha.trans hu.1, h.trans_le hb⟩] at this
        exact absurd hu.1 (not_le.2 this)
    · exact Or.inl (by rw [h]; rfl)

theorem cdf_upper (hs : 0 < s) (hn : ∀ i, CircleLength (νn i) s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle)
    (hl : Tendsto νn l (𝓝 ν)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {c : ℝ}
    (hc : cdf ν s x b - cdf ν s x a < c) : ∀ᶠ i in l, cdf (νn i) s x b - cdf (νn i) s x a < c := by
  have hK : IsClosed (circleFrom x '' Icc a b) := (isCompact_Icc.image (continuous_circleFrom x)).isClosed
  have h1 := FiniteMeasure.limsup_measure_closed_le_of_tendsto hl hK
  have hc0 : 0 < c := (sub_nonneg.2 (cdf_mono hs H hab)).trans_lt hc
  have h2 : l.limsup (fun i => (νn i : Measure ℂ) (circleFrom x '' Icc a b)) < ENNReal.ofReal (c * s) := by
    refine h1.trans_lt ?_
    rw [arc_closed hs H hx ha hab hb]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hc0 hs)).2 (mul_lt_mul_of_pos_right hc hs)
  filter_upwards [eventually_lt_of_limsup_lt h2] with i hi
  rw [arc_closed hs (hn i) hx ha hab hb, ENNReal.ofReal_lt_ofReal_iff (mul_pos hc0 hs)] at hi
  exact lt_of_mul_lt_mul_right hi hs.le

theorem cdf_tendsto (hs : 0 < s) (hn : ∀ i, CircleLength (νn i) s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle)
    (hl : Tendsto νn l (𝓝 ν)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : Tendsto (fun i => cdf (νn i) s x u) l (𝓝 (cdf ν s x u)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have := cdf_upper hs hn H hx hl hu.1 hu.2 le_rfl (c := 1 - a) (by rw [cdf_one hs H]; linarith)
    filter_upwards [this] with i hi
    rw [cdf_one hs (hn i)] at hi; linarith
  · have := cdf_upper hs hn H hx hl le_rfl hu.1 hu.2 (c := a) (by rw [cdf_zero]; linarith)
    filter_upwards [this] with i hi
    rw [cdf_zero] at hi; linarith

theorem circleFrom_dist (hx : x ∈ boundaryCircle) (u v : ℝ) : dist (circleFrom x u) (circleFrom x v) ≤ 2 * Real.pi * |u - v| := by
  have h1 : ‖x‖ = 1 := hx
  rw [dist_eq_norm, circleFrom, circleFrom, ← mul_sub, norm_mul, h1, one_mul]
  have e : Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I) - Complex.exp ((2 * Real.pi * v : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * v : ℝ) * Complex.I) * (Complex.exp (Complex.I * (2 * Real.pi * (u - v) : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

/-- Convergence of the inverse functions. -/
theorem inverse_close (hs : 0 < s) (hn : ∀ i, CircleLength (νn i) s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle)
    (hl : Tendsto νn l (𝓝 ν)) (N : ℕ) (hN : 0 < N) :
    ∀ᶠ i in l, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, cdf ν s x u = cdf (νn i) s x v → |u - v| ≤ 2 / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have grid : ∀ j ≤ N, (j / N : ℝ) ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨by positivity, (div_le_one hN').2 (Nat.cast_le.2 hj)⟩
  have h1 : ∀ᶠ i in l, ∀ j ∈ Finset.range N, cdf ν s x (j / N) < cdf (νn i) s x ((j + 1 : ℕ) / N) ∧
      cdf (νn i) s x (j / N) < cdf ν s x ((j + 1 : ℕ) / N) := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have h2 : cdf ν s x (j / N) < cdf ν s x ((j + 1 : ℕ) / N) := cdf_strict hs H hx (grid j hj'.le) (grid (j + 1) hj')
      (div_lt_div_of_pos_right (Nat.cast_lt.2 (Nat.lt_succ_self j)) hN')
    exact ((cdf_tendsto hs hn H hx hl (grid (j + 1) hj')).eventually (lt_mem_nhds h2)).and
      ((cdf_tendsto hs hn H hx hl (grid j hj'.le)).eventually (gt_mem_nhds h2))
  -- a grid cell between two points at distance more than `2/N`
  have cell : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, 2 / N < v - u → ∃ j ∈ Finset.range N, u ≤ (j : ℝ) / N ∧ ((j + 1 : ℕ) : ℝ) / N ≤ v := by
    intro u hu v hv h
    refine ⟨⌈u * N⌉₊, ?_, (le_div_iff₀ hN').2 (Nat.le_ceil _), ?_⟩
    · rw [Finset.mem_range]
      have h3 := Nat.ceil_lt_add_one (mul_nonneg hu.1 hN'.le)
      have h4 : 2 < (v - u) * N := (div_lt_iff₀ hN').1 h
      have : ((⌈u * N⌉₊ : ℕ) : ℝ) < N := by nlinarith [hv.2]
      exact_mod_cast this
    · rw [div_le_iff₀ hN']
      have h3 := Nat.ceil_lt_add_one (mul_nonneg hu.1 hN'.le)
      have h4 : 2 < (v - u) * N := (div_lt_iff₀ hN').1 h
      push_cast; nlinarith
  filter_upwards [h1] with i hi u hu v hv e
  by_contra h
  rw [not_le, lt_abs] at h
  rcases h with h | h
  · obtain ⟨j, hj, h2, h3⟩ := cell v hv u hu (by linarith)
    have := (hi j hj).2
    have h4 := cdf_mono (x := x) hs (hn i) h2
    have h5 := cdf_mono (x := x) hs H h3
    linarith
  · obtain ⟨j, hj, h2, h3⟩ := cell u hu v hv (by linarith)
    have := (hi j hj).1
    have h4 := cdf_mono (x := x) hs (hn i) h3
    have h5 := cdf_mono (x := x) hs H h2
    linarith

theorem label_unif (hs : 0 < s) (hn : ∀ i, CircleLength (νn i) s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle)
    (hl : Tendsto νn l (𝓝 ν)) : TendstoUniformly (fun i t => boundaryLabel (νn i) x t) (boundaryLabel ν x) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * Real.pi / ε)
  have hN' : (0 : ℝ) < N := lt_trans (by positivity) hN
  filter_upwards [inverse_close hs hn H hx hl N (Nat.cast_pos.1 hN')] with i hi t
  rw [← label_fract ν, ← label_fract (νn i : Measure ℂ)]
  have ht : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  obtain ⟨u, hu, e1⟩ := cdf_surj hs H hx ht
  obtain ⟨v, hv, e2⟩ := cdf_surj hs (hn i) hx ht
  have h1 : boundaryLabel ν x (Int.fract t) = circleFrom x u := by rw [← e1, label_cdf hs H hx hu]
  have h2 : boundaryLabel (νn i) x (Int.fract t) = circleFrom x v := by rw [← e2, label_cdf hs (hn i) hx hv]
  rw [h1, h2]
  refine (circleFrom_dist hx u v).trans_lt ?_
  have h3 := hi u hu v hv (e1.trans e2.symm)
  calc 2 * Real.pi * |u - v| ≤ 2 * Real.pi * (2 / N) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 4 * Real.pi / N := by ring
    _ < ε := by rw [div_lt_iff₀ hN']; rw [div_lt_iff₀ hε] at hN; linarith

end Conv

/-! ## Measurability -/

/-- The normalized length as a kernel. -/
def lenKer : Kernel (FiniteMeasure ℂ) ℂ where
  toFun ν := lengthProbability ν
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have h : ∀ B : Set ℂ, MeasurableSet B → Measurable fun ν : FiniteMeasure ℂ => (ν : Measure ℂ) B := fun B hB =>
      (Measure.measurable_coe hB).comp measurable_subtype_coe
    exact ((h _ MeasurableSet.univ).inv).mul (h B hB)

theorem lengthProbability_le (ν : Measure ℂ) : lengthProbability ν univ ≤ 1 := by
  show (ν univ)⁻¹ * ν univ ≤ 1
  exact ENNReal.inv_mul_le_one _

instance : IsFiniteKernel lenKer := ⟨⟨1, ENNReal.one_lt_top, fun _ => lengthProbability_le _⟩⟩

theorem len_smul (ν : FiniteMeasure ℂ) (B : Set ℂ) : (ν : Measure ℂ) B = (ν : Measure ℂ) univ * lenKer ν B := by
  show _ = (ν : Measure ℂ) univ * (((ν : Measure ℂ) univ)⁻¹ * (ν : Measure ℂ) B)
  by_cases h : (ν : Measure ℂ) univ = 0
  · rw [h, zero_mul]; exact measure_mono_null (subset_univ B) h
  · rw [← mul_assoc, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_mul]

theorem measurable_mass : Measurable fun ν : FiniteMeasure ℂ => (ν : Measure ℂ) univ :=
  (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe

theorem measurable_arc (u : ℝ) : Measurable fun p : FiniteMeasure ℂ × ℂ => (p.1 : Measure ℂ) (initialArc p.2 u) := by
  have e : (fun p : FiniteMeasure ℂ × ℂ => (p.1 : Measure ℂ) (initialArc p.2 u)) =
      fun p => (p.1 : Measure ℂ) univ * lenKer p.1 (initialArc p.2 u) := funext fun p => len_smul _ _
  rw [e]
  refine (measurable_mass.comp measurable_fst).mul ?_
  have hS : MeasurableSet {q : (FiniteMeasure ℂ × ℂ) × ℂ | q.2 ∈ initialArc q.1.2 u} :=
    (measurableSet_circle.preimage measurable_snd).inter
      (measurableSet_lt (measurable_turn.comp (measurable_fst.snd.prodMk measurable_snd)) measurable_const)
  exact Kernel.measurable_kernel_prodMk_left (κ := lenKer.comap (Prod.fst : FiniteMeasure ℂ × ℂ → FiniteMeasure ℂ) measurable_fst) hS

theorem measurable_label : Measurable (fun p : FiniteMeasure ℂ × ℂ × ℝ => boundaryLabel (p.1 : Measure ℂ) p.2.1 p.2.2) := by
  set T : ℝ → Set (FiniteMeasure ℂ × ℂ × ℝ) := fun u =>
    {p | ENNReal.ofReal (Int.fract p.2.2) * (p.1 : Measure ℂ) univ ≤ (p.1 : Measure ℂ) (initialArc p.2.1 u)} with hT
  have mT : ∀ u, MeasurableSet (T u) := fun u => measurableSet_le
    ((measurable_fract.comp measurable_snd.snd).ennreal_ofReal.mul (measurable_mass.comp measurable_fst))
    ((measurable_arc u).comp (measurable_fst.prodMk measurable_snd.fst))
  have mono : ∀ {u v : ℝ}, u ≤ v → T u ⊆ T v := fun h p hp => le_trans hp (measure_mono (arc_mono _ h))
  have key : Measurable fun p : FiniteMeasure ℂ × ℂ × ℝ => sInf {u : ℝ | u ∈ Icc 0 1 ∧ p ∈ T u} := by
    refine measurable_of_Iio fun a => ?_
    have e : (fun p : FiniteMeasure ℂ × ℂ × ℝ => sInf {u : ℝ | u ∈ Icc 0 1 ∧ p ∈ T u}) ⁻¹' Iio a =
        (T 1 ∩ ⋃ q ∈ {q : ℚ | (q : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (q : ℝ) < a}, T q) ∪ ((T 1)ᶜ ∩ {_p | 0 < a}) := by
      ext p
      have bdd : BddBelow {u : ℝ | u ∈ Icc 0 1 ∧ p ∈ T u} := ⟨0, fun u hu => hu.1.1⟩
      by_cases h1 : p ∈ T 1
      · have hne : {u : ℝ | u ∈ Icc 0 1 ∧ p ∈ T u}.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
        simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, h1, true_and, mem_compl_iff, not_true, false_and, or_false,
          mem_iUnion, exists_prop]
        rw [csInf_lt_iff bdd hne]
        constructor
        · rintro ⟨u, ⟨hu, hp⟩, hua⟩
          rcases hu.2.lt_or_eq with h2 | h2
          · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min h2 hua)
            exact ⟨q, ⟨⟨hu.1.trans hq1.le, (hq2.trans_le (min_le_left _ _)).le⟩, hq2.trans_le (min_le_right _ _)⟩, mono hq1.le hp⟩
          · exact ⟨1, by simpa using h2 ▸ hua, by simpa using h1⟩
        · rintro ⟨q, ⟨hq, hqa⟩, hp⟩
          exact ⟨q, ⟨hq, hp⟩, hqa⟩
      · have h0 : {u : ℝ | u ∈ Icc 0 1 ∧ p ∈ T u} = ∅ := by
          ext u; exact ⟨fun h => h1 (mono h.1.2 h.2), fun h => h.elim⟩
        simp only [mem_preimage, h0, Real.sInf_empty, mem_Iio, mem_union, mem_inter_iff, h1, false_and, mem_compl_iff, not_false_eq_true,
          true_and, false_or]
        rfl
    rw [e]
    exact ((mT 1).inter (MeasurableSet.biUnion (to_countable {q : ℚ | (q : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (q : ℝ) < a}) fun q _ => mT q)).union ((mT 1).compl.inter (MeasurableSet.const _))
  have h2 : Measurable fun q : ℂ × ℝ => circleFrom q.1 q.2 := by unfold circleFrom; fun_prop
  exact h2.comp (measurable_snd.fst.prodMk key)

end CriticalFK.P91
