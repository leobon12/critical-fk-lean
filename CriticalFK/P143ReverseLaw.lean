import CriticalFK.P143Reverse

/-! # P143, part 2b. Time reversal preserves the Cauchy path law -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 MoT.Lev

variable {μ : Measure SP}

lemma rev_levy (hμ : IsC μ) (q : ℝ≥0) : IsLevy (fun t w => (rev q w).val t) μ := by
  have := hμ.prob
  have hm : ∀ t, Measurable (fun w => (rev q w).val t) := fun t =>
    (measurable_eval t).comp (measurable_rev q)
  have hlaw : ∀ t, HasLaw (fun w => (rev q w).val t) (cauchyMeasure 0 (cauchyTimeScale t)) μ := by
    intro t
    have h := rev_incr_law hμ q (zero_le (a := t))
    rw [tsub_zero] at h
    refine h.congr ?_
    filter_upwards [rev_zero hμ q] with w hw
    rw [hw, sub_zero]
  refine ⟨fun t => (hm t).aemeasurable, rev_zero hμ q, ?_, ?_, .of_forall fun w => (rev q w).property⟩
  · intro n t ht
    have hU := MoT.S35S1.indep_antitone hμ.levy.indep (fun i => q - min (t i) q)
      fun a b h => tsub_le_tsub_left (min_le_min_right q (ht h)) q
    have hU' := hU.comp (fun _ x => -x) fun _ => measurable_id.neg
    have hV := hμ.levy.indep n (fun i => max (t i) q) fun a b h => max_le_max_right q (ht h)
    have hf : Measurable[past μ q] (fun (w : SP) (i : Fin n) =>
        -(w.val (q - min (t i.succ) q) - w.val (q - min (t i.castSucc) q))) :=
      (@measurable_pi_iff SP (Fin n) (fun _ => ℝ) (past μ q) _ _).2 fun i =>
        ((past_eval hμ tsub_le_self).sub (past_eval hμ tsub_le_self)).neg
    have hi := indep_past_shift hμ hf
      (G := fun (w : SP) (i : Fin n) => w.val (max (t i.succ) q - q) - w.val (max (t i.castSucc) q - q))
      (Measurable.of_eval fun i => (measurable_eval _).sub (measurable_eval _))
    have h := MoT.S35S1.iIndepFun_add
      (fun i => (((measurable_eval _).sub (measurable_eval _)).neg).aemeasurable)
      (fun i => ((measurable_eval _).sub (measurable_eval _)).aemeasurable) hU' hV
      (hi.congr (ae_eq_refl _) (.of_forall fun w => by
        funext i
        simp only [shift_val, add_tsub_cancel_of_le (le_max_right _ q), Pi.sub_apply]
        ring))
    refine h.congr fun i => ?_
    filter_upwards [rev_incr_ae hμ q (t i.castSucc) (t i.succ)] with w hw
    rw [hw]
    simp only [neg_sub, Pi.sub_apply]
  · intro s t hst
    have h1 := rev_incr_law hμ q hst
    exact ⟨h1.aemeasurable, (hlaw (t - s)).aemeasurable, h1.map_eq.trans (hlaw _).map_eq.symm⟩

/-- **Time reversal at a fixed time preserves the law.** -/
theorem rev_preserving (hμ : IsC μ) (q : ℝ≥0) : MeasurePreserving (rev q) μ μ := by
  refine preserving_of hμ (measurable_rev q) (rev_levy hμ q) fun t => ?_
  have h := rev_incr_law hμ q (zero_le (a := t))
  rw [tsub_zero] at h
  refine h.congr ?_
  filter_upwards [rev_zero hμ q] with w hw
  rw [hw, sub_zero]

end CriticalFK.P143
