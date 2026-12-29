import CriticalFK.S08DefsFamilies
import CriticalFK.F04ExitMeasurability

/-! Joint measurability in the path and the level: values and left limits, first strict
crossing, fork split, strictness; and the càdlàg concatenation in `redirectCorner`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P165
open S08 F14

/-! ### Concatenation -/

lemma concat_cadlag {E : Type*} [TopologicalSpace E] {g c : ℝ≥0 → E} (hg : IsCadlag g)
    (hc : IsCadlag c) (T : ℝ≥0) : IsCadlag fun t => if t < T then g t else c (t - T) := by
  have hcont : Continuous fun t : ℝ≥0 => t - T := continuous_id.sub continuous_const
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rcases lt_or_ge x T with hx | hx
    · have he : (fun t => if t < T then g t else c (t - T)) =ᶠ[𝓝[>] x] g := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with t ht
        exact ite_eq_left ht
      exact (hg.isRightContinuous x).congr_of_eventuallyEq he (ite_eq_left hx)
    · have he : (fun t => if t < T then g t else c (t - T)) =ᶠ[𝓝[>] x] fun t => c (t - T) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact ite_eq_right (not_lt.2 (hx.trans (le_of_lt ht)))
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ he (ite_eq_right (not_lt.2 hx))
      have h1 : ContinuousWithinAt (fun t : ℝ≥0 => t - T) (Ioi x) x := hcont.continuousWithinAt
      exact ContinuousWithinAt.comp (g := c) (f := fun t : ℝ≥0 => t - T) (t := Ioi (x - T))
        (hc.isRightContinuous (x - T)) h1 fun t ht => (tsub_lt_tsub_iff_right hx).2 ht
  · rcases le_or_gt x T with hx | hx
    · obtain ⟨l, hl⟩ := hg.tendsto_nhdsLT x
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (ite_eq_left (lt_of_lt_of_le ht hx)).symm
    · obtain ⟨l, hl⟩ := hc.tendsto_nhdsLT (x - T)
      refine ⟨l, (hl.comp (f := fun t : ℝ≥0 => t - T) (x := 𝓝[<] x) ?_).congr' ?_⟩
      · refine tendsto_nhdsWithin_iff.2 ⟨hcont.continuousWithinAt, ?_⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx), self_mem_nhdsWithin]
          with t ht ht'
        have h2 : t < x := ht'
        exact (tsub_lt_tsub_iff_right (le_of_lt ht)).2 h2
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)] with t ht
        exact (ite_eq_right (not_lt.2 (le_of_lt ht))).symm

lemma concat_cadlag' {E : Type*} [TopologicalSpace E] {g c : ℝ≥0 → E} (hg : IsCadlag g)
    (hc : IsCadlag c) (τ : ℝ≥0∞) :
    IsCadlag fun t : ℝ≥0 => if (t : ℝ≥0∞) < τ then g t else c (t - τ.toNNReal) := by
  rcases eq_or_ne τ ⊤ with rfl | h
  · simpa using hg
  · have := concat_cadlag hg hc τ.toNNReal
    convert this using 3 with t
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal h]

lemma continuous_split (a : Side) (u : ℝ) : Continuous fun z => redirectSplit z a u := by
  cases a <;> (unfold redirectSplit; fun_prop)

lemma redirected_cadlag (v child : S07.CornerPath) (a : Side) (u : ℝ) :
    IsCadlag (redirectedValues v child a u) :=
  concat_cadlag' (v.2.property.continuous_comp (continuous_split a u)) child.2.property _

/-- Clause 5: the fallback in `redirectCorner` is never used. -/
theorem redirect_values (v child : S07.CornerPath) (a : Side) (u : ℝ) (t : ℝ≥0) :
    (redirectCorner v child a u).2.val t = redirectedValues v child a u t := by
  unfold redirectCorner
  rw [dite_eq_left (redirected_cadlag v child a u)]

/-! ### Values, left limits, first crossing -/

lemma measurable_coord (a : S07.Side) : Measurable (S07.coordinate a) := by
  cases a
  · exact measurable_fst
  · exact measurable_snd

lemma measurable_value : Measurable fun p : S07.CornerPath × ℝ≥0 => p.1.2.val p.2 :=
  F04.measurable_cadlag_evaluation.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

lemma measurable_sidePath (a : S07.Side) :
    Measurable fun p : S07.CornerPath × ℝ≥0 => S07.sidePath p.1 a p.2 :=
  (measurable_coord a).comp measurable_value

lemma side_cadlag (v : S07.CornerPath) (a : S07.Side) : IsCadlag (S07.sidePath v a) := by
  cases a
  · exact v.2.property.continuous_comp continuous_fst
  · exact v.2.property.continuous_comp continuous_snd

lemma measurable_sideLeft (a : S07.Side) :
    Measurable fun p : S07.CornerPath × ℝ≥0 => S07.sideLeft p.1 a p.2 := by
  let r : ℕ → ℝ≥0 := fun n => 1 - 1 / ((n : ℝ≥0) + 1)
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (p : S07.CornerPath × ℝ≥0) => S07.sidePath p.1 a (p.2 * r n)) (fun n =>
      (measurable_sidePath a).comp (measurable_fst.prodMk (measurable_snd.mul_const _))) ?_
  rw [tendsto_pi_nhds]
  rintro ⟨v, t⟩
  rcases eq_or_ne t 0 with rfl | ht
  · have : S07.sideLeft v a 0 = S07.sidePath v a 0 :=
      leftLim_eq_of_eq_bot _ (show 𝓝[<] (0 : ℝ≥0) = ⊥ by simp)
    simp only [zero_mul, this]
    exact tendsto_const_nhds
  · refine ((side_cadlag v a).tendsto_nhdsLT_leftLim t).comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => ?_⟩)
    · have h1 : Tendsto r atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.const_mul t
    · have h1 : r n < 1 := tsub_lt_self one_pos (by positivity)
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.2 ht) h1

lemma exists_nnrat {t s : ℝ≥0} (h : t < s) : ∃ q : ℚ≥0, t < (q : ℝ≥0) ∧ (q : ℝ≥0) < s := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have h0 : 0 ≤ q := by exact_mod_cast t.2.trans h1.le
  refine ⟨⟨q, h0⟩, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe]
  · exact h1
  · exact h2

/-- Right continuity: strict inequalities are seen at rational times. -/
lemma exists_rat {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {t s : ℝ≥0} {c : ℝ} (hts : t < s) (h : f t < c) :
    ∃ q : ℚ≥0, t < (q : ℝ≥0) ∧ (q : ℝ≥0) < s ∧ f q < c := by
  have h1 := ((hf.isRightContinuous t).eventually_lt_const h).and (Ioo_mem_nhdsGT hts)
  obtain ⟨r, hr, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hts).1 h1
  obtain ⟨q, h2, h3⟩ := exists_nnrat hr
  have h4 := hsub ⟨h2, h3⟩
  exact ⟨q, h2, h4.2.2, h4.1⟩

lemma swallow_lt_iff (v : S07.CornerPath) (a : S07.Side) (u : ℝ) (s : ℝ≥0∞) :
    swallowingTime v a u < s ↔ ∃ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) < v.1 ∧
      S07.sidePath v a (q : ℝ≥0) < u ∧ ((q : ℝ≥0) : ℝ≥0∞) < s := by
  unfold swallowingTime
  rw [iInf_lt_iff]
  constructor
  · rintro ⟨⟨t, ht, hu⟩, hs⟩
    obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_min ht hs)
    obtain ⟨q, h1, h2, h3⟩ := exists_rat (side_cadlag v a) (ENNReal.coe_lt_coe.1 hr) hu
    have h4 := (ENNReal.coe_lt_coe.2 h2).trans hr'
    exact ⟨q, h4.trans_le (min_le_left _ _), h3, h4.trans_le (min_le_right _ _)⟩
  · rintro ⟨q, h1, h2, h3⟩
    exact ⟨⟨q, h1, h2⟩, h3⟩

lemma measurable_swallow (a : S07.Side) :
    Measurable fun p : S07.CornerPath × ℝ => swallowingTime p.1 a p.2 := by
  refine measurable_of_Iio fun s => ?_
  have : (fun p : S07.CornerPath × ℝ => swallowingTime p.1 a p.2) ⁻¹' Iio s = ⋃ q : ℚ≥0,
      {p | ((q : ℝ≥0) : ℝ≥0∞) < p.1.1} ∩ ({p | S07.sidePath p.1 a (q : ℝ≥0) < p.2} ∩
        {_p | ((q : ℝ≥0) : ℝ≥0∞) < s}) := by
    ext p
    simp only [mem_preimage, mem_Iio, swallow_lt_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  rw [this]
  refine .iUnion fun q => (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
    ((measurableSet_lt ((measurable_sidePath a).comp (measurable_fst.prodMk measurable_const))
      measurable_snd).inter (MeasurableSet.const _))

lemma measurable_swallowNN (a : S07.Side) :
    Measurable fun p : S07.CornerPath × ℝ => (swallowingTime p.1 a p.2).toNNReal :=
  (measurable_swallow a).ennreal_toNNReal

lemma measurable_forkSplit (a : Side) :
    Measurable fun p : S07.CornerPath × ℝ => forkSplit p.1 a p.2 := by
  have h1 := (measurable_sidePath (continuumSide a)).comp
    (measurable_fst.prodMk (measurable_swallowNN (continuumSide a)))
  have h2 := (measurable_sideLeft (continuumSide a)).comp
    (measurable_fst.prodMk (measurable_swallowNN (continuumSide a)))
  cases a
  · exact (h2.sub measurable_snd).prodMk (measurable_snd.sub h1)
  · exact (measurable_snd.sub h1).prodMk (h2.sub measurable_snd)

/-- Clause 4, jointly in the level. -/
theorem measurable_redirectCorner (a : Side) :
    Measurable fun p : (S07.CornerPath × S07.CornerPath) × ℝ =>
      redirectCorner p.1.1 p.1.2 a p.2 := by
  have hτ : Measurable fun p : (S07.CornerPath × S07.CornerPath) × ℝ =>
      swallowingTime p.1.1 (continuumSide a) p.2 :=
    (measurable_swallow _).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have he : (fun p : (S07.CornerPath × S07.CornerPath) × ℝ => redirectCorner p.1.1 p.1.2 a p.2) =
      fun p => (swallowingTime p.1.1 (continuumSide a) p.2 + p.1.2.1,
        ⟨redirectedValues p.1.1 p.1.2 a p.2, redirected_cadlag _ _ _ _⟩) := by
    funext p
    unfold redirectCorner
    rw [dite_eq_left (redirected_cadlag p.1.1 p.1.2 a p.2)]
  rw [he]
  refine (hτ.add (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
    (Measurable.subtype_mk (Measurable.of_eval fun t => ?_))
  refine Measurable.ite (measurableSet_lt measurable_const hτ) ?_ ?_
  · have h1 : Measurable fun p : (S07.CornerPath × S07.CornerPath) × ℝ => p.1.1.2.val t :=
      measurable_value.comp ((measurable_fst.comp measurable_fst).prodMk measurable_const)
    cases a
    · exact (h1.fst.sub measurable_snd).prodMk (h1.snd.add measurable_snd)
    · exact (h1.fst.add measurable_snd).prodMk (h1.snd.sub measurable_snd)
  · exact measurable_value.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_const.sub hτ.ennreal_toNNReal))

/-! ### Strictness -/

lemma strict_iff (v : S07.CornerPath) (a : S07.Side) (u : ℝ) : StrictSwallow v a u ↔
    swallowingTime v a u < v.1 ∧ 0 < swallowingTime v a u ∧
    u < S07.sideLeft v a (swallowingTime v a u).toNNReal ∧
    S07.sidePath v a (swallowingTime v a u).toNNReal < u ∧
    ∀ h : ℚ≥0, ((h : ℝ≥0) : ℝ≥0∞) < swallowingTime v a u → ∃ m : ℕ, ∀ q : ℚ≥0, q ≤ h →
      u + 1 / ((m : ℝ) + 1) ≤ S07.sidePath v a (q : ℝ≥0) := by
  unfold StrictSwallow
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun H h hh => ?_, fun H h hh => ?_⟩
  · obtain ⟨ε, hε, h1⟩ := H h hh
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    exact ⟨m, fun q hq => (by linarith [(h1 (q : ℝ≥0) (by exact_mod_cast hq)).1])⟩
  · obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hh
    obtain ⟨h', h1, h2⟩ := exists_nnrat (ENNReal.coe_lt_coe.1 hr)
    change h < (h' : ℝ≥0) at h1
    change (h' : ℝ≥0) < r at h2
    obtain ⟨m, hm⟩ := H h' ((ENNReal.coe_lt_coe.2 h2).trans hr')
    have hv : ∀ t < (h' : ℝ≥0), u + 1 / ((m : ℝ) + 1) ≤ S07.sidePath v a t := by
      intro t ht
      by_contra hc
      obtain ⟨q, -, h4, h5⟩ := exists_rat (side_cadlag v a) ht (not_le.1 hc)
      exact absurd (hm q (by exact_mod_cast h4.le)) (not_le.2 h5)
    refine ⟨1 / ((m : ℝ) + 1), by positivity, fun t ht => ⟨hv t (ht.trans_lt h1), fun h0 => ?_⟩⟩
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
    exact ge_of_tendsto ((side_cadlag v a).tendsto_nhdsLT_leftLim t)
      (eventually_nhdsWithin_of_forall fun s hs => hv s (lt_trans hs (ht.trans_lt h1)))

lemma measurableSet_strict (a : S07.Side) :
    MeasurableSet {p : S07.CornerPath × ℝ | StrictSwallow p.1 a p.2} := by
  have hτ := measurable_swallow a
  have hT := measurable_fst.prodMk (measurable_swallowNN a)
  simp only [strict_iff, ofPred_and, ofPred_forall]
  refine (measurableSet_lt hτ (measurable_fst.comp measurable_fst)).inter
    ((measurableSet_lt measurable_const hτ).inter
    ((measurableSet_lt measurable_snd ((measurable_sideLeft a).comp hT)).inter
    ((measurableSet_lt ((measurable_sidePath a).comp hT) measurable_snd).inter
      (.iInter fun h => ?_))))
  have : {p : S07.CornerPath × ℝ | ((h : ℝ≥0) : ℝ≥0∞) < swallowingTime p.1 a p.2 →
      ∃ m : ℕ, ∀ q : ℚ≥0, q ≤ h → p.2 + 1 / ((m : ℝ) + 1) ≤ S07.sidePath p.1 a (q : ℝ≥0)} =
      {p | ((h : ℝ≥0) : ℝ≥0∞) < swallowingTime p.1 a p.2}ᶜ ∪ ⋃ m : ℕ, ⋂ q : ℚ≥0, ⋂ _ : q ≤ h,
        {p | p.2 + 1 / ((m : ℝ) + 1) ≤ S07.sidePath p.1 a (q : ℝ≥0)} := by
    ext p; simp [imp_iff_not_or]
  refine this ▸ (measurableSet_lt measurable_const hτ).compl.union (.iUnion fun m => .iInter fun q =>
    .iInter fun _ => measurableSet_le (measurable_snd.add_const _)
      ((measurable_sidePath a).comp (measurable_fst.prodMk measurable_const)))

end CriticalFK.P165
