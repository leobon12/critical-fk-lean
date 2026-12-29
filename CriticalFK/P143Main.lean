import CriticalFK.P143Transfer
import CriticalFK.P143Contour
import CriticalFK.S07StatementsLifetime
import CriticalFK.S07StatementsPolarity

/-! # P143, part 22. Lemma 5.5a -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 F04.Jumps S07

lemma exists_dn {t : ℝ≥0} {T : ℝ≥0∞} (h : (t : ℝ≥0∞) < T) :
    ∃ i, t < TopologicalSpace.denseSeq ℝ≥0 i ∧ (TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0∞) < T := by
  obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 (ENNReal.coe_lt_coe.1 h1))
  exact ⟨i, hi.1, (ENNReal.coe_lt_coe.2 hi.2).trans h2⟩

lemma sh_left {q : ℝ≥0} {c : ℝ × ℝ} {w w' : CadlagPath} (h : ∀ r < q, w'.val r = c + w.val r) :
    Sh q c.1 (leftPath w).val (leftPath w').val := fun r hr => by
  change (w'.val r).1 = c.1 + (w.val r).1; rw [h r hr]; rfl

lemma sh_right {q : ℝ≥0} {c : ℝ × ℝ} {w w' : CadlagPath} (h : ∀ r < q, w'.val r = c + w.val r) :
    Sh q c.2 (rightPath w).val (rightPath w').val := fun r hr => by
  change (w'.val r).2 = c.2 + (w.val r).2; rw [h r hr]; rfl

theorem corner_good {P : Measure CadlagPath} (hP : IsCauchyPairLaw P) {z : ℝ × ℝ}
    {Q : Measure LifetimePath} (hQ : F04.IsCornerTransform P z Q) :
    ∀ᵐ v ∂Q, ∀ s t : ℝ≥0, (t : ℝ≥0∞) < v.1 →
      ¬ PairBad (leftPath v.2).val (rightPath v.2).val s t := by
  obtain ⟨μ, hμ, hpair⟩ := raw_pair hP
  have h0 := hpair.quasiMeasurePreserving.ae (ae_pair_good hμ)
  have h1 : ∀ᵐ v ∂Q, ∀ i : ℕ, (TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0∞) < v.1 →
      v.2 ∉ {w : CadlagPath | ∃ y : ℝ≥0 × ℝ≥0, y.2 < TopologicalSpace.denseSeq ℝ≥0 i ∧
        PairBad (leftPath w).val (rightPath w).val y.1 y.2} := by
    refine ae_all_iff.2 fun i => transfer hQ (fun ν _ => ?_) ?_ _ ?_
    · apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0 × ℝ≥0) ν
        (E := {p : CadlagPath × (ℝ≥0 × ℝ≥0) | p.2.2 < TopologicalSpace.denseSeq ℝ≥0 i ∧
          PairBad (leftPath p.1).val (rightPath p.1).val p.2.1 p.2.2})
      exact (measurableSet_lt measurable_snd.snd measurable_const).inter
        (meas_pairBad (measurable_leftPath.comp measurable_fst) (measurable_rightPath.comp measurable_fst)
          measurable_snd.fst measurable_snd.snd)
    · filter_upwards [h0] with w hw
      rintro ⟨y, _, hy⟩
      exact hw _ _ hy
    · rintro w w' c h ⟨y, hy, hb⟩
      exact ⟨y, hy, (sh_left h).bad (sh_right h) (leftPath w).property (rightPath w).property hy hb⟩
  filter_upwards [h1] with v hv s t ht hb
  obtain ⟨i, h2, h3⟩ := exists_dn ht
  exact hv i h3 ⟨(s, t), h2, hb⟩

theorem corner_fixed {P : Measure CadlagPath} (hP : IsCauchyPairLaw P) {z : ℝ × ℝ}
    {Q : Measure LifetimePath} (hQ : F04.IsCornerTransform P z Q) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ v ∂Q, (t : ℝ≥0∞) < v.1 →
      ¬ (Loc (leftPath v.2).val t ∨ Loc (rightPath v.2).val t) := by
  obtain ⟨μ, hμ, hpair⟩ := raw_pair hP
  have := hμ.prob
  have h0 : ∀ᵐ w ∂P, ¬ (Loc (leftPath w).val t ∨ Loc (rightPath w).val t) := by
    filter_upwards [hpair.quasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_fst.ae (no_fixed_record hμ ht)),
      hpair.quasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_snd.ae (no_fixed_record hμ ht))] with w h1 h2 h
    exact h.elim h1 h2
  have h1 : ∀ᵐ v ∂Q, ∀ i : ℕ, (TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0∞) < v.1 →
      v.2 ∉ {w : CadlagPath | t < TopologicalSpace.denseSeq ℝ≥0 i ∧
        (Loc (leftPath w).val t ∨ Loc (rightPath w).val t)} := by
    refine ae_all_iff.2 fun i => transfer hQ (fun ν _ => ?_) ?_ _ ?_
    · exact (MeasurableSet.inter (.const _) ((meas_loc measurable_leftPath measurable_const).union
        (meas_loc measurable_rightPath measurable_const))).nullMeasurableSet
    · filter_upwards [h0] with w hw h using hw h.2
    · rintro w w' c h ⟨hy, hb⟩
      exact ⟨hy, hb.imp ((sh_left h).loc (leftPath w).property hy)
        ((sh_right h).loc (rightPath w).property hy)⟩
  filter_upwards [h1] with v hv h hb
  obtain ⟨i, h2, h3⟩ := exists_dn h
  exact hv i h3 ⟨h2, hb⟩

lemma regular_of {v : CornerPath} (h : ∀ s t : ℝ≥0, (t : ℝ≥0∞) < v.1 →
    ¬ PairBad (leftPath v.2).val (rightPath v.2).val s t) : Regular v where
  link a s t ht hl := h s t ht (Or.inl (by cases a; exacts [Or.inl hl, Or.inr hl]))
  common t ht hl := h 0 t ht (Or.inr (Or.inl hl))
  own a t hj := by
    have hn := jump_ne hj
    cases a
    · exact ⟨fun hf => h 0 t hj.2.1 (Or.inr (Or.inr (Or.inl ⟨hn, Or.inl (Or.inl hf)⟩))),
        fun hf => h 0 t hj.2.1 (Or.inr (Or.inr (Or.inl ⟨hn, Or.inl (Or.inr hf)⟩)))⟩
    · exact ⟨fun hf => h 0 t hj.2.1 (Or.inr (Or.inr (Or.inr ⟨hn, Or.inl (Or.inl hf)⟩))),
        fun hf => h 0 t hj.2.1 (Or.inr (Or.inr (Or.inr ⟨hn, Or.inl (Or.inr hf)⟩)))⟩
  other a b t hab hj hl := by
    have hn := jump_ne hj
    cases a <;> cases b
    · exact hab rfl
    · exact h 0 t hj.2.1 (Or.inr (Or.inr (Or.inl ⟨hn, Or.inr hl⟩)))
    · exact h 0 t hj.2.1 (Or.inr (Or.inr (Or.inr ⟨hn, Or.inr hl⟩)))
    · exact hab rfl

lemma fixed_of {v : CornerPath} (hv : CornerRegular v) {t : ℝ≥0}
    (h : ¬ (Loc (leftPath v.2).val t ∨ Loc (rightPath v.2).val t)) (a : Side) :
    ¬ NontrivialIncident v a t := fun hi => by
  have hl := incident_loc hv hi
  cases a
  · exact h (Or.inl hl)
  · exact h (Or.inr hl)

/-- **Lemma 5.5a.** The only hypothesis is Lemma 5.1. -/
theorem L5_5a_of (h1 : CriticalFK.S07.L5_1) : CriticalFK.S07.L5_5a := by
  intro z hz
  obtain ⟨hP, hL⟩ := h1
  obtain ⟨hQ, hreg, _⟩ := hL z hz
  have hprob : IsProbabilityMeasure (cornerLaw z) := hQ.1
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hreg, corner_good hP hQ] with v hv hg
    have hG := regular_of hg
    exact ⟨polarity hv hG, jump_clauses hv hG⟩
  · intro t ht
    filter_upwards [hreg, corner_fixed hP hQ ht] with v hv hf hlt a
    exact fixed_of hv (hf hlt) a
  · let S : Set (CornerPath × ℝ) := {p | 0 < p.2 ∧ ENNReal.ofReal p.2 < p.1.1 ∧
      (Loc (leftPath p.1.2).val (Real.toNNReal p.2) ∨ Loc (rightPath p.1.2).val (Real.toNNReal p.2))}
    have hS : MeasurableSet S := by
      refine (measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) measurable_fst.fst).inter
          ((meas_loc (measurable_leftPath.comp measurable_fst.snd) ?_).union
            (meas_loc (measurable_rightPath.comp measurable_fst.snd) ?_))) <;>
      exact measurable_real_toNNReal.comp measurable_snd
    have h2 : ∀ᵐ v ∂cornerLaw z, ∀ᵐ t : ℝ, (v, t) ∉ S := by
      refine (Measure.ae_ae_comm (p := fun v t => (v, t) ∉ S) hS.compl).2 (.of_forall fun t => ?_)
      rcases le_or_gt t 0 with h | h
      · exact .of_forall fun v hv => absurd hv.1 (not_lt.2 h)
      · filter_upwards [corner_fixed hP hQ (Real.toNNReal_pos.2 h)] with v hv hs
        exact hv hs.2.1 hs.2.2
    filter_upwards [hreg, h2] with v hv h2
    refine measure_mono_null ?_ (measure_eq_zero_iff_ae_notMem.2 h2 : volume {t : ℝ | (v, t) ∈ S} = 0)
    rintro t ⟨ht, hlt, a, hi⟩
    refine ⟨ht, hlt, ?_⟩
    by_contra hn
    exact fixed_of hv hn a hi

end CriticalFK.P143

#print axioms CriticalFK.P143.L5_5a_of
