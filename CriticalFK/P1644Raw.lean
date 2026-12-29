import CriticalFK.P143Transfer
import CriticalFK.F04BoundaryPolarity

/-! P1644: the symmetric Cauchy path does not come back to a special value: the value at time 0, at a
fixed time, at a jump, or at a two-sided local minimum. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1644
open F04 MoT.Lev P143

variable {μ : Measure SP}

/-- A fixed level which is not zero is never reached, also not by a left limit. -/
theorem avoid_level (hμ : IsC μ) {c : ℝ} (hc : c ≠ 0) : ∀ᵐ w ∂μ, ∀ t, ¬ Val w.val t c := by
  have := hμ.prob
  filter_upwards [Boundary.scalar_avoids_all_times hμ.levy measurable_joint (fun w => w.property) hμ.law hc] with w hw t hv
  exact hv.elim (hw.1 t).1 (hw.1 t).2

/-- The path stopped at `q`. -/
def stopS (q : ℝ≥0) (w : SP) : SP := ⟨fun t => w.val (min t q), by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rcases lt_or_ge a q with h | h
    · have h1 := w.property.isRightContinuous a
      rw [ContinuousWithinAt] at h1 ⊢
      rw [min_eq_left h.le]
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT h] with s hs
      rw [min_eq_left hs.2.le]
    · rw [ContinuousWithinAt, min_eq_right h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [min_eq_right (h.trans (le_of_lt hs))]
  · rcases le_or_gt a q with h | h
    · obtain ⟨l, hl⟩ := w.property.tendsto_nhdsLT a
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [min_eq_left ((le_of_lt hs).trans h)]
    · refine ⟨w.val q, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT h] with s hs
      rw [min_eq_right hs.1.le]⟩

theorem stopS_val (q : ℝ≥0) (w : SP) (t : ℝ≥0) : (stopS q w).val t = w.val (min t q) := rfl

theorem measurable_stopS (q : ℝ≥0) : Measurable (stopS q) :=
  Measurable.subtype_mk (Measurable.of_eval fun _ => measurable_eval _)

theorem past_stopS (hμ : IsC μ) (q : ℝ≥0) : Measurable[past μ q] (stopS q) := by
  have h : Measurable[past μ q] fun (w : SP) (t : ℝ≥0) => w.val (min t q) :=
    (@measurable_pi_iff SP ℝ≥0 (fun _ => ℝ) (past μ q) _ _).2 fun t => past_eval hμ (min_le_right _ _)
  change Measurable[past μ q, MeasurableSpace.comap Subtype.val MeasurableSpace.pi] (stopS q)
  rw [measurable_comap_iff]
  exact h

/-- **Fubini at a fixed time**: past and future are independent. -/
theorem split_ae (hμ : IsC μ) (q : ℝ≥0) {E : Set (SP × SP)}
    (hE : ∀ (ν : Measure (SP × SP)) [SFinite ν], NullMeasurableSet E ν)
    (h : ∀ᵐ w ∂μ, ∀ᵐ v ∂μ, (stopS q w, v) ∉ E) : ∀ᵐ w ∂μ, (stopS q w, shift q w) ∉ E := by
  have := hμ.prob
  have m1 : Measurable fun w => (stopS q w, shift q w) := (measurable_stopS q).prodMk (measurable_shift q)
  have m2 : Measurable (Prod.map (stopS q) (id : SP → SP)) := (measurable_stopS q).prodMap measurable_id
  have hi : IndepFun (stopS q) (shift q) μ := indep_past_shift hμ (past_stopS hμ q) (G := id) measurable_id
  have e : μ.map (fun w => (stopS q w, shift q w)) = (μ.prod μ).map (Prod.map (stopS q) id) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_stopS q).aemeasurable (measurable_shift q).aemeasurable).1 hi,
      (shift_preserving hμ q).map_eq, ← Measure.map_prod_map _ _ (measurable_stopS q) measurable_id, Measure.map_id]
  have hn : NullMeasurableSet (Prod.map (stopS q) id ⁻¹' E) (μ.prod μ) :=
    (hE ((μ.prod μ).map (Prod.map (stopS q) id))).preimage ⟨m2, Measure.AbsolutelyContinuous.rfl⟩
  have h0 : (μ.prod μ) (Prod.map (stopS q) id ⁻¹' E) = 0 := by
    rw [Measure.prod_apply₀ hn]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h] with w hw
    exact measure_eq_zero_iff_ae_notMem.2 hw
  have h1 : (μ.map fun w => (stopS q w, shift q w)) E = 0 := by
    rw [e, Measure.map_apply₀ m2.aemeasurable (by rw [← e] at *; exact hE _), h0]
  rw [Measure.map_apply₀ m1.aemeasurable (hE _)] at h1
  exact measure_eq_zero_iff_ae_notMem.1 h1

theorem meas_Val {X : Type*} [MeasurableSpace X] {w : X → SP} (hw : Measurable w) {t : X → ℝ≥0} (ht : Measurable t)
    {h : X → ℝ} (hh : Measurable h) : MeasurableSet {x | Val (w x).val (t x) (h x)} :=
  (measurableSet_eq_fun (meas_val hw ht) hh).union (measurableSet_eq_fun (meas_left hw ht) hh)

/-- Values of the shifted path. -/
theorem shift_Val {q t : ℝ≥0} (h : q < t) (w : SP) {a : ℝ} (hv : Val w.val t a) : Val (shift q w).val (t - q) (a - w.val q) := by
  have hqt : q + (t - q) = t := add_tsub_cancel_of_le h.le
  rcases hv with hv | hv
  · left; rw [shift_val, hqt, hv]
  · right
    have := leftNeBot (tsub_pos_of_lt h)
    apply tendsto_nhds_unique ((shift q w).property.tendsto_nhdsLT_leftLim (t - q))
    have h5 : Tendsto (fun u => q + u) (𝓝[<] (t - q)) (𝓝[<] t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h8 := (show Continuous fun u : ℝ≥0 => q + u by fun_prop).tendsto (t - q)
        rw [hqt] at h8
        exact h8.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact lt_tsub_iff_left.1 (show u < t - q from hu)
    have h6 := ((w.property.tendsto_nhdsLT_leftLim t).comp h5).sub_const (w.val q)
    rwa [hv] at h6

/-- The value at a fixed positive time is not a fixed number. -/
theorem value_ne (hμ : IsC μ) {q : ℝ≥0} (hq : 0 < q) (c : ℝ) : ∀ᵐ w ∂μ, w.val q ≠ c := by
  have h : (cauchyMeasure 0 (cauchyTimeScale q)) {c} = 0 := by
    have hne := SmallBall.scale_ne_zero hq
    have : cauchyMeasure 0 (cauchyTimeScale q) ≪ volume := by
      rw [cauchyMeasure_of_scale_ne_zero _ hne]
      exact withDensity_absolutelyContinuous _ _
    exact this (measure_singleton c)
  have h1 := (hμ.law q).measure_eq (measurableSet_singleton c)
  exact measure_eq_zero_iff_ae_notMem.1 (h1.trans h)

/-- **The path does not come back to its start.** -/
theorem no_return (hμ : IsC μ) : ∀ᵐ w ∂μ, ∀ t, 0 < t → ¬ Val w.val t 0 := by
  have h1 : ∀ᵐ w ∂μ, ∀ n : ℕ, (stopS (1 / ((n : ℝ≥0) + 1)) w, shift (1 / ((n : ℝ≥0) + 1)) w) ∉
      {x : SP × SP | ∃ t : ℝ≥0, Val x.2.val t (-x.1.val (1 / ((n : ℝ≥0) + 1)))} := by
    refine ae_all_iff.2 fun n => split_ae hμ _ (fun ν _ => ?_) ?_
    · apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) ν
        (E := {x : (SP × SP) × ℝ≥0 | Val x.1.2.val x.2 (-x.1.1.val (1 / ((n : ℝ≥0) + 1)))})
      exact meas_Val measurable_fst.snd measurable_snd ((measurable_eval _).comp measurable_fst.fst).neg
    · filter_upwards [value_ne hμ (show (0:ℝ≥0) < 1 / ((n : ℝ≥0) + 1) by positivity) 0] with w hw
      have hc : -(stopS (1 / ((n : ℝ≥0) + 1)) w).val (1 / ((n : ℝ≥0) + 1)) ≠ 0 := by
        rw [stopS_val, min_self]; exact neg_ne_zero.2 hw
      filter_upwards [avoid_level hμ hc] with v hv
      rintro ⟨t, ht⟩
      exact hv t ht
  filter_upwards [h1] with w hw t ht hv
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ≥0) ht
  refine hw n ⟨t - 1 / ((n : ℝ≥0) + 1), ?_⟩
  have := shift_Val hn w hv
  rw [zero_sub] at this
  change Val _ _ (-w.val (min (1 / ((n : ℝ≥0) + 1)) (1 / ((n : ℝ≥0) + 1))))
  rwa [min_self]

/-- **The value at a fixed time is taken at no other time.** -/
theorem fixed_value (hμ : IsC μ) {a : ℝ≥0} (ha : 0 < a) : ∀ᵐ w ∂μ, ∀ t, t ≠ a → ¬ Val w.val t (w.val a) := by
  have h0 := no_return hμ
  filter_upwards [(shift_preserving hμ a).quasiMeasurePreserving.ae h0, (back_preserving hμ a).quasiMeasurePreserving.ae h0,
    h0, hμ.levy.zero] with w h1 h2 h3 h4 t hne hv
  rcases lt_or_gt_of_ne hne with h | h
  · rcases eq_or_lt_of_le (zero_le (a := t)) with h5 | h5
    · subst h5
      refine h3 a ha (Or.inl ?_)
      rcases hv with hv | hv
      · rw [← hv]; exact h4
      · rw [leftLim_zero] at hv; rw [← hv]; exact h4
    · have := back_Val h5 h w hv
      rw [sub_self] at this
      exact h2 _ (tsub_pos_of_lt h) this
  · have := shift_Val h w hv
    rw [sub_self] at this
    exact h1 _ (tsub_pos_of_lt h) this

/-- `h` is a special value of the path at `s`. -/
def Spec (f : ℝ≥0 → ℝ) (s : ℝ≥0) (h : ℝ) : Prop :=
  Val f s h ∧ (s = 0 ∨ Function.leftLim f s ≠ f s ∨ (BackAt f s h ∧ FwdAt f s h))

theorem meas_Spec {X : Type*} [MeasurableSpace X] {w : X → SP} (hw : Measurable w) {t : X → ℝ≥0} (ht : Measurable t)
    {h : X → ℝ} (hh : Measurable h) : MeasurableSet {x | Spec (w x).val (t x) (h x)} :=
  (meas_Val hw ht hh).inter ((ht (measurableSet_singleton 0)).union
    ((measurableSet_eq_fun (meas_left hw ht) (meas_val hw ht)).compl.union ((meas_back hw ht hh).inter (meas_fwd hw ht hh))))

/-- There are only countably many special values. -/
theorem spec_countable (w : SP) : {h | ∃ s, Spec w.val s h}.Countable := by
  let d := TopologicalSpace.denseSeq ℝ≥0
  have h1 : (⋃ s ∈ {s | Function.leftLim w.val s ≠ w.val s}, ({w.val s, Function.leftLim w.val s} : Set ℝ)).Countable :=
    (MoT.S32L4.countable_jumps w.property).biUnion fun s _ => (Set.toFinite _).countable
  have h2 : (range fun p : ℕ × ℕ => sInf (w.val '' Ioo (d p.1) (d p.2))).Countable := countable_range _
  refine ((h1.union h2).union (countable_singleton (w.val 0))).mono ?_
  rintro h ⟨s, hv, hs⟩
  rcases hs with rfl | hs | ⟨hb, hf⟩
  · right
    rcases hv with hv | hv
    · exact hv.symm
    · rw [leftLim_zero] at hv; exact hv.symm
  · left; left
    refine mem_iUnion₂.2 ⟨s, hs, ?_⟩
    rcases hv with rfl | rfl <;> simp
  · left; right
    obtain ⟨i, hi, h3⟩ := back_iff.1 hb
    obtain ⟨j, hj, h4⟩ := fwd_iff.1 hf
    refine ⟨(i, j), ?_⟩
    have h5 : h ≤ w.val s := le_value_of w.property hj h4
    have h6 : ∀ r ∈ Ioo (d i) (d j), h ≤ w.val r := fun r hr => by
      rcases lt_trichotomy r s with h | rfl | h
      · exact h3 r ⟨hr.1, h⟩
      · exact h5
      · exact h4 r ⟨h, hr.2⟩
    have hne : (w.val '' Ioo (d i) (d j)).Nonempty := ⟨_, s, ⟨hi, hj⟩, rfl⟩
    refine le_antisymm ?_ (le_csInf hne fun _ ⟨r, hr, e⟩ => e ▸ h6 r hr)
    have hB : BddBelow (w.val '' Ioo (d i) (d j)) := ⟨h, fun _ ⟨r, hr, e⟩ => e ▸ h6 r hr⟩
    rcases hv with hv | hv
    · rw [← hv]; exact csInf_le hB ⟨s, ⟨hi, hj⟩, rfl⟩
    · have := leftNeBot (zero_le.trans_lt hi)
      rw [← hv]
      refine ge_of_tendsto (w.property.tendsto_nhdsLT_leftLim s) ?_
      filter_upwards [Ioo_mem_nhdsLT hi] with r hr
      exact csInf_le hB ⟨r, ⟨hr.1, hr.2.trans hj⟩, rfl⟩

theorem Sh.spec {q s : ℝ≥0} {c : ℝ} {f f' : ℝ≥0 → ℝ} {h : ℝ} (H : Sh q c f f') (hf : IsCadlag f) (hs : s < q)
    (hv : Spec f s h) : Spec f' s (c + h) :=
  ⟨H.val hf hs hv.1, hv.2.imp_right fun h => h.imp (H.jump hf hs) fun h => ⟨H.back hs h.1, H.fwd hs h.2⟩⟩

/-- **A special value is not taken again.** -/
theorem no_revisit (hμ : IsC μ) : ∀ᵐ w ∂μ, ∀ s t h, s < t → Spec w.val s h → ¬ Val w.val t h := by
  let d := TopologicalSpace.denseSeq ℝ≥0
  have h1 : ∀ᵐ w ∂μ, ∀ i : ℕ, (stopS (d i) w, shift (d i) w) ∉
      {x : SP × SP | ∃ y : (ℝ≥0 × ℝ≥0) × ℝ, 0 < y.1.2 ∧ Spec x.1.val y.1.1 y.2 ∧ Val x.2.val y.1.2 (y.2 - x.1.val (d i))} := by
    refine ae_all_iff.2 fun i => split_ae hμ _ (fun ν _ => ?_) (.of_forall fun w => ?_)
    · apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := (ℝ≥0 × ℝ≥0) × ℝ) ν
        (E := {x : (SP × SP) × ((ℝ≥0 × ℝ≥0) × ℝ) | 0 < x.2.1.2 ∧ Spec x.1.1.val x.2.1.1 x.2.2 ∧
          Val x.1.2.val x.2.1.2 (x.2.2 - x.1.1.val (d i))})
      exact (measurableSet_lt measurable_const measurable_snd.fst.snd).inter
        ((meas_Spec measurable_fst.fst measurable_snd.fst.fst measurable_snd.snd).inter
          (meas_Val measurable_fst.snd measurable_snd.fst.snd
            (measurable_snd.snd.sub ((measurable_eval _).comp measurable_fst.fst))))
    · have h2 : ∀ᵐ v ∂μ, ∀ h ∈ {h | ∃ s, Spec (stopS (d i) w).val s h}, ∀ t, 0 < t → ¬ Val v.val t (h - (stopS (d i) w).val (d i)) := by
        refine (ae_ball_iff (spec_countable _)).2 fun h _ => ?_
        by_cases hc : h - (stopS (d i) w).val (d i) = 0
        · rw [hc]; exact no_return hμ
        · exact (avoid_level hμ hc).mono fun v hv t _ => hv t
      filter_upwards [h2] with v hv
      rintro ⟨⟨⟨s, t⟩, h⟩, ht, hs, hv'⟩
      exact hv h ⟨s, hs⟩ t ht hv'
  filter_upwards [h1] with w hw s t h hst hs hv
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hst)
  have H : Sh (d i) 0 w.val (stopS (d i) w).val := fun r hr => by rw [stopS_val, min_eq_left hr.le, zero_add]
  refine hw i ⟨((s, t - d i), h), tsub_pos_of_lt hi.2, ?_, ?_⟩
  · have := Sh.spec H w.property hi.1 hs
    rwa [zero_add] at this
  · have := shift_Val hi.2 w hv
    change Val _ _ (h - w.val (min (d i) (d i)))
    rwa [min_self]

/-- **The value of the second path at a jump of the first one is taken at no other time.** -/
theorem no_revisit_other (hμ : IsC μ) : ∀ᵐ p ∂μ.prod μ, ∀ s t, s ≠ t → Function.leftLim p.1.val s ≠ p.1.val s →
    ¬ Val p.2.val t (p.2.val s) := by
  have := hμ.prob
  let B : Set (SP × SP) := {p | ∃ y : ℝ≥0 × ℝ≥0, y.1 ≠ y.2 ∧ Function.leftLim p.1.val y.1 ≠ p.1.val y.1 ∧ Val p.2.val y.2 (p.2.val y.1)}
  have hB : NullMeasurableSet B (μ.prod μ) := by
    apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0 × ℝ≥0) (μ.prod μ)
      (E := {q : (SP × SP) × (ℝ≥0 × ℝ≥0) | q.2.1 ≠ q.2.2 ∧ Function.leftLim q.1.1.val q.2.1 ≠ q.1.1.val q.2.1 ∧
        Val q.1.2.val q.2.2 (q.1.2.val q.2.1)})
    exact (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd).compl.inter
      ((measurableSet_eq_fun (meas_left measurable_fst.fst measurable_snd.fst) (meas_val measurable_fst.fst measurable_snd.fst)).compl.inter
        (meas_Val measurable_fst.snd measurable_snd.snd (meas_val measurable_fst.snd measurable_snd.fst)))
  have h0 : (μ.prod μ) B = 0 := by
    rw [Measure.prod_apply₀ hB]
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun w => ?_)
    have h : ∀ᵐ v ∂μ, ∀ s ∈ {t | Function.leftLim w.val t ≠ w.val t}, ∀ t, t ≠ s → ¬ Val v.val t (v.val s) :=
      (ae_ball_iff (MoT.S32L4.countable_jumps w.property)).2 fun t ht => by
        refine fixed_value hμ ?_
        rcases eq_or_lt_of_le (zero_le (a := t)) with h | h
        · subst h; exact absurd (leftLim_zero _) ht
        · exact h
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h] with v hv
    rintro ⟨y, h1, h2, h3⟩
    exact hv _ h2 _ h1.symm h3
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp s t h1 h2 h3 using hp ⟨(s, t), h1, h2, h3⟩

end CriticalFK.P1644
#print axioms CriticalFK.P1644.no_revisit
#print axioms CriticalFK.P1644.no_revisit_other
