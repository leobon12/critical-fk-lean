import CriticalFK.P2186

/-! P2262, part 1: the value of a side after a jump was not taken before (`caller_twin`). For the raw path this is `P1644.no_revisit` for the reversed path; it goes to the corner path, the split and the callers as in P2186Law. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2262
open S08 S07 I01 P1645 P143 P1644
open P1153 (path tot)

/-- One path: the value after a jump was not taken before. -/
theorem new_value {μ : Measure SP} (hμ : IsC μ) : ∀ᵐ w ∂μ, ∀ s t : ℝ≥0, s < t → J w.val t → ¬ Val w.val s (w.val t) := by
  have h1 : ∀ᵐ w ∂μ, ∀ i : ℕ, ∀ s t h, s < t → Spec (back (TopologicalSpace.denseSeq ℝ≥0 i) w).val s h → ¬ Val (back (TopologicalSpace.denseSeq ℝ≥0 i) w).val t h :=
    ae_all_iff.2 fun i => (back_preserving hμ _).quasiMeasurePreserving.ae (no_revisit hμ)
  filter_upwards [h1, no_return hμ, hμ.levy.zero] with w h1 h2 h3 s t hst hj hv
  have h3 : w.val 0 = 0 := h3
  rcases eq_or_lt_of_le (zero_le (a := s)) with h0 | h0
  · subst h0
    refine h2 t hst (.inl ?_)
    rcases hv with hv | hv
    · rw [← hv, h3]
    · rw [← hv, leftLim_zero, h3]
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioi (nonempty_Ioi (a := t))
  have hi : t < TopologicalSpace.denseSeq ℝ≥0 i := hi
  set q := TopologicalSpace.denseSeq ℝ≥0 i
  have ht : 0 < t := h0.trans hst
  refine h1 i (q - t) (q - s) (w.val t - w.val q) (tsub_lt_tsub_left_of_le hi.le hst) ⟨back_Val ht hi w (.inl rfl), .inr (.inl ?_)⟩ (back_Val h0 (hst.trans hi) w hv)
  rw [back_leftLim (tsub_pos_of_lt hi) tsub_le_self, back_val (tsub_lt_self (ht.trans hi) ht), back_sub hi.le]
  intro e
  exact hj (by linarith)

/-- A side has at the time s the value which it gets by the jump at the later time t. -/
def Twin (W : Fin 2 → SP) (s t : ℝ≥0) : Prop := ∃ i, s < t ∧ J (W i).val t ∧ Val (W i).val s ((W i).val t)

theorem meas_twin {X : Type*} [MeasurableSpace X] {W : X → Fin 2 → SP} (hW : Measurable W) {s t : X → ℝ≥0} (hs : Measurable s) (ht : Measurable t) : MeasurableSet {x | Twin (W x) (s x) (t x)} := by
  have hi : ∀ i, Measurable fun x => W x i := fun i => (measurable_pi_apply i).comp hW
  have e : {x | Twin (W x) (s x) (t x)} = ⋃ i : Fin 2, {x | s x < t x ∧ J (W x i).val (t x) ∧ Val (W x i).val (s x) ((W x i).val (t x))} := by
    ext x; simp only [Twin, mem_ofPred_eq, mem_iUnion]
  rw [e]
  exact .iUnion fun i => (measurableSet_lt hs ht).inter ((meas_J (hi i) ht).inter (meas_Val (hi i) hs (meas_val (hi i) ht)))

theorem corner_twin {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : ∀ᵐ v ∂cornerLaw z, ∀ s t : ℝ≥0, (t : ℝ≥0∞) < v.1 → ¬ Twin (two v.2) s t := by
  obtain ⟨hP, hL⟩ := P149.L5_1_of
  obtain ⟨hQ, -, -⟩ := hL z hz
  have h0 : ∀ᵐ w ∂rawCauchyLaw, ∀ s t, ¬ Twin (two w) s t := by
    obtain ⟨μ, hμ, hpair⟩ := raw_pair hP
    have := hμ.prob
    filter_upwards [hpair.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae (new_value hμ)),
      hpair.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae (new_value hμ))] with w h1 h2 s t
    rintro ⟨i, a, b, c⟩
    fin_cases i
    · exact h1 s t a b c
    · exact h2 s t a b c
  have h1 : ∀ᵐ v ∂cornerLaw z, ∀ i : ℕ, (TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0∞) < v.1 →
      v.2 ∉ {w : RawPath | ∃ y : ℝ≥0 × ℝ≥0, y.2 < TopologicalSpace.denseSeq ℝ≥0 i ∧ Twin (two w) y.1 y.2} := by
    refine ae_all_iff.2 fun i => transfer hQ (fun ν _ => ?_) ?_ _ ?_
    · exact MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0 × ℝ≥0) ν
        (E := {p : RawPath × (ℝ≥0 × ℝ≥0) | p.2.2 < TopologicalSpace.denseSeq ℝ≥0 i ∧ Twin (two p.1) p.2.1 p.2.2})
        ((measurableSet_lt measurable_snd.snd measurable_const).inter (meas_twin (measurable_two.comp measurable_fst) measurable_snd.fst measurable_snd.snd))
    · filter_upwards [h0] with w hw
      rintro ⟨y, _, hy⟩
      exact hw _ _ hy
    · rintro w w' c h ⟨y, hy, k, a, b, d⟩
      have H := sh_two h k
      refine ⟨y, hy, k, a, H.jump (two w k).property hy b, ?_⟩
      rw [H _ hy]
      exact H.val (two w k).property (a.trans hy) d
  filter_upwards [h1] with v hv s t ht hb
  obtain ⟨i, h2, h3⟩ := exists_dn ht
  exact hv i h3 ⟨(s, t), h2, hb⟩

/-- The same before the end of a path of a caller. -/
def Again (w : S12.SidePath) : Prop := ∃ y : ℝ≥0 × ℝ≥0, 0 < tot w y.2 ∧ Twin (side w) y.1 y.2

theorem again_null (μ : Measure S12.SidePath) [SFinite μ] : NullMeasurableSet {w | Again w} μ := by
  have hk : ∀ i, Measurable fun q : S12.SidePath × (ℝ≥0 × ℝ≥0) => side q.1 i := fun i => (measurable_pi_apply i).comp (measurable_side.comp measurable_fst)
  exact MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0 × ℝ≥0) μ (E := {q : S12.SidePath × (ℝ≥0 × ℝ≥0) | 0 < tot q.1 q.2.2 ∧ Twin (side q.1) q.2.1 q.2.2})
    ((measurableSet_lt measurable_const ((meas_val (hk 0) measurable_snd.snd).add (meas_val (hk 1) measurable_snd.snd))).inter (meas_twin (measurable_side.comp measurable_fst) measurable_snd.fst measurable_snd.snd))

theorem finite_split : IsFiniteMeasure (uniformSplitLaw 1) := by
  have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
  refine ⟨?_⟩
  rw [uniformSplitLaw, Measure.bind_apply .univ hk.aemeasurable]
  calc _ ≤ ∫⁻ _ in Ioo (0:ℝ) 1, (1 : ℝ≥0∞) := lintegral_mono fun u => P165.cornerLaw_mass P149.L5_1_of _
    _ < ⊤ := by simp

theorem split_twin (L : ℝ) : ∀ᵐ v ∂uniformSplitLaw 1, ¬ Again (P661.limPath v L) := by
  have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
  have hf := finite_split
  have hn : NullMeasurableSet {v | ¬ Again (P661.limPath v L)} (uniformSplitLaw 1) :=
    ((again_null ((uniformSplitLaw 1).map fun v => P661.limPath v L)).preimage ⟨P1677.measurable_lim L, Measure.AbsolutelyContinuous.rfl⟩).compl
  refine ae_mix hk.aemeasurable hn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := ⟨by simpa using hu.1, by simpa using hu.2⟩
  filter_upwards [corner_twin hz, (P149.L5_1_of.2 _ hz).2.1] with v h1 hr
  rintro ⟨⟨s, t⟩, h2, i, h3, h5, h6⟩
  rw [P1677.tot_limPath] at h2
  rcases le_or_gt L 0 with hL | hL
  · have e : ∀ t : ℝ≥0, P1677.fac L * t = 0 := fun t => by rw [P1677.fac, Real.toNNReal_of_nonpos (inv_nonpos.2 hL), zero_mul]
    have hq := hr.2.2.2.1 0 (by exact_mod_cast hr.1)
    rw [e] at h2
    have h4 : 0 < (v.2.val 0).1 := hq.1
    have h5 : 0 < (v.2.val 0).2 := hq.2
    nlinarith
  · have h4 : ((P1677.fac L * t : ℝ≥0) : ℝ≥0∞) < v.1 := by
      by_contra hn
      rw [hr.2.2.2.2.2.1 _ (not_lt.1 hn)] at h2
      simp at h2
    have D : Dil L (P1677.fac L) (two v.2 i).val (side (P661.limPath v L) i).val :=
      ⟨hL, P1677.fac_pos hL, fun t => by fin_cases i <;> rfl, (two v.2 i).property⟩
    exact h1 _ _ h4 ⟨i, mul_lt_mul_of_pos_left h3 (P1677.fac_pos hL), D.jump h5, by rw [← D.at]; exact D.val h6⟩

end CriticalFK.P2262
