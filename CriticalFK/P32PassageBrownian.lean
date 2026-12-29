import CriticalFK.P32PassagePath
import CriticalFK.P32PassageLaplace
import MoT.Pf.S02_C0

/-! Brownian first hitting and strict first passage agree at every fixed level. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P32.Passage

open MoT.Lev MoT.Pf.S22_G5a

lemma ae_negative_near_zero :
    ∀ᵐ w : C(ℝ≥0, ℝ) ∂wiener,
      ∀ ε : ℝ≥0, 0 < ε → ∃ t ≤ ε, w t < 0 := by
  have hb : IsPreBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => -w t + w 0) wiener :=
    brownian.toIsPreBrownianReal.neg.congr fun t => by
      filter_upwards [ae_zero] with w hw
      simp [hw]
  have hn := MoT.Pf.S02_C0.ae_pos_near_zero hb
    (fun t => (ContinuousMap.measurable_eval t).neg.add (ContinuousMap.measurable_eval 0))
    (fun w => w.continuous.neg.add continuous_const) (fun w => by ring)
  filter_upwards [hn, ae_zero] with w hw h0 ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨t, ht, hneg⟩ := hw n
  refine ⟨t, ht.2.le.trans (by simpa only [QuantumZipper.GermZeroOne.epsSeq, one_div] using hn.le), ?_⟩
  rw [h0, add_zero] at hneg
  linarith

lemma ae_unbounded_below :
    ∀ᵐ w : C(ℝ≥0, ℝ) ∂wiener, ∀ a : ℝ, ∃ t, w t < a := by
  have hb : IsPreBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t - w 0) wiener :=
    brownian.toIsPreBrownianReal.congr fun t => by
      filter_upwards [ae_zero] with w hw
      simp [hw]
  have hn := MoT.Pf.S02_C0.ae_below hb
    (fun t => (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval 0))
    (fun w => w.continuous.sub continuous_const) (fun w => sub_self _)
  filter_upwards [hn, ae_zero] with w hw h0 a
  simpa only [h0, sub_zero] using hw a

lemma ae_hits_level (a : ℝ≥0) :
    ∀ᵐ w ∂wiener, w ∈ MoT.Pf.S17_N17_5b.hits 0 (-(a : ℝ)) := by
  filter_upwards [ae_zero, ae_unbounded_below] with w h0 hb
  obtain ⟨t, ht⟩ := hb (-(a : ℝ))
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ t)
    w.continuous.continuousOn (show -(a : ℝ) ∈ Icc (w t) (w 0) from
      ⟨ht.le, by rw [h0]; exact neg_nonpos.2 a.coe_nonneg⟩)
  exact ⟨s, by simpa only [MoT.Pf.S17_N17_5b.driftP, ContinuousMap.coe_mk,
    zero_mul, add_zero] using hs⟩

abbrev Post (a : ℝ≥0) : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) :=
  MoT.Pf.S17_N17_5b.post 0 (-(a : ℝ))

lemma measurable_post (a : ℝ≥0) : Measurable (Post a) :=
  MoT.Pf.S17_N17_5b.measurable_post 0 (-(a : ℝ))

lemma map_hit_post (a : ℝ≥0) :
    wiener.map (fun w => (Hit a w, Post a w)) =
      (wiener.map (Hit a)).prod wiener := by
  have h := MoT.Pf.S17_N17_5b.map_hit_post 0 (-(a : ℝ))
  have hr : MoT.wiener.restrict (MoT.Pf.S17_N17_5b.hits 0 (-(a : ℝ))) = wiener := by
    rw [← MoT.Pf.S17_N17_5a.lev_wiener_eq]
    exact Measure.restrict_eq_self_of_ae_mem (ae_hits_level a)
  rw [hr] at h
  have hD : MoT.Pf.S17_N17_5b.D 0 = wiener := by
    unfold MoT.Pf.S17_N17_5b.D
    have hd : MoT.Pf.S17_N17_5b.driftP 0 = id := by
      funext w
      ext t
      simp [MoT.Pf.S17_N17_5b.driftP]
    rw [hd, Measure.map_id, ← MoT.Pf.S17_N17_5a.lev_wiener_eq]
  rwa [hD] at h

lemma map_post (a : ℝ≥0) : wiener.map (Post a) = wiener := by
  have : IsProbabilityMeasure (wiener.map (Hit a)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_hit a).aemeasurable).2 inferInstance
  have h := congrArg (Measure.map Prod.snd) (map_hit_post a)
  rw [Measure.map_map measurable_snd ((measurable_hit a).prodMk (measurable_post a)),
    Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

lemma hit_eq_time_ae (a : ℝ≥0) :
    ∀ᵐ w ∂wiener, Hit a w = Time w a := by
  have hpost : ∀ᵐ w ∂wiener,
      ∀ ε : ℝ≥0, 0 < ε → ∃ t ≤ ε, Post a w t < 0 := by
    exact ae_of_ae_map (μ := wiener)
      (p := fun w => ∀ ε : ℝ≥0, 0 < ε → ∃ t ≤ ε, w t < 0)
      (measurable_post a).aemeasurable (by rw [map_post]; exact ae_negative_near_zero)
  filter_upwards [hpost, ae_zero, ae_unbounded_below] with w hw h0 hb
  have hn : {t | w t < -(a : ℝ)}.Nonempty := hb (-(a : ℝ))
  apply le_antisymm
  · apply csInf_le (OrderBot.bddBelow _)
    change MoT.Pf.S17_N17_5b.driftP 0 w (Time w a) = -(a : ℝ)
    simpa only [MoT.Pf.S17_N17_5b.driftP, ContinuousMap.coe_mk, zero_mul, add_zero]
      using at_level w.continuous h0 a hn
  · apply le_of_forall_gt_imp_ge_of_dense
    intro b hb'
    obtain ⟨u, hu, hw⟩ := hw (b - Hit a w) (tsub_pos_of_lt hb')
    have hv : w (Hit a w + u) < -(a : ℝ) := by
      change w (Hit a w + u) + 0 * (Hit a w + u : ℝ≥0) - (-(a : ℝ)) < 0 at hw
      simp only [zero_mul, add_zero] at hw
      linarith
    have ht : Time w a ≤ Hit a w + u :=
      csInf_le (OrderBot.bddBelow _) (show Hit a w + u ∈ {t | w t < -(a : ℝ)} from hv)
    exact ht.trans ((add_le_add_right hu (Hit a w)).trans_eq
      (add_tsub_cancel_of_le hb'.le))

#print axioms hit_eq_time_ae

end CriticalFK.P32.Passage
