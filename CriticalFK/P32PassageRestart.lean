import CriticalFK.P32PassageBrownian

/-! Restarting Brownian passage at a fixed level, including its past. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P32.Passage

open MoT.Lev MoT.Pf.S22_G5a

lemma ae_post (a : ℝ≥0) {p : C(ℝ≥0, ℝ) → Prop} (hp : ∀ᵐ w ∂wiener, p w) :
    ∀ᵐ w ∂wiener, p (Post a w) :=
  ae_of_ae_map (μ := wiener) (p := p) (measurable_post a).aemeasurable
    (by rw [map_post]; exact hp)

lemma time_add_ae (a : ℝ≥0) :
    ∀ᵐ w : C(ℝ≥0, ℝ) ∂wiener, ∀ b : ℝ≥0,
      Time w (a + b) = Time w a + Time (Post a w) b := by
  filter_upwards [ae_zero, ae_unbounded_below, hit_eq_time_ae a] with w h0 hb he b
  have hn : ¬ BddBelow (range w) := by
    rintro ⟨r, hr⟩
    obtain ⟨t, ht⟩ := hb r
    exact (not_le.2 ht) (hr ⟨t, rfl⟩)
  have hat := at_level w.continuous h0 a (hb (-(a : ℝ)))
  have hp : (fun u => w (Time w a + u) - w (Time w a)) = (Post a w : ℝ≥0 → ℝ) := by
    funext u
    simp only [Post, MoT.Pf.S17_N17_5b.post, MoT.Pf.S17_N17_5b.driftP,
      ContinuousMap.coe_mk, zero_mul, add_zero]
    rw [hat, ← he]
  have h := MoT.Pf.S27_F3.lineTime_add w.continuous.isCadlag hn b.coe_nonneg hat
  rw [hp] at h
  exact h

lemma hit_increment_ae {a b : ℝ≥0} (hab : a ≤ b) :
    ∀ᵐ w ∂wiener,
      (Hit b w : ℝ) - Hit a w = (Hit (b - a : ℝ≥0) (Post a w) : ℝ) := by
  filter_upwards [time_add_ae a, hit_eq_time_ae a, hit_eq_time_ae b,
    ae_post a (hit_eq_time_ae (b - a))] with w hw ha hb hp
  have h := hw (b - a)
  rw [add_tsub_cancel_of_le hab, ← ha, ← hb, ← hp] at h
  have hc := congrArg NNReal.toReal h
  simp only [NNReal.coe_add] at hc
  linarith

def Stop (a : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => w (min t (Hit a w)), w.continuous.comp (continuous_id.min continuous_const)⟩

lemma measurable_stop (a : ℝ≥0) : Measurable (Stop a) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  exact MoT.measurable_eval_path.comp
    (measurable_id.prodMk (measurable_const.min (measurable_hit a)))

lemma stop_coe (a : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
    (Stop a w : ℝ≥0 → ℝ) = MoT.Pf.S17_N17_5b.stop 0 (-(a : ℝ)) w := by
  funext t
  simp [Stop, MoT.Pf.S17_N17_5b.stop, MoT.Pf.S17_N17_5b.driftP]

lemma indep_stop_post (a : ℝ≥0) : IndepFun (Stop a) (Post a) wiener := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A H hA hH
  have hA' : MeasurableSet[MeasurableSpace.comap
      (fun w : C(ℝ≥0, ℝ) => (w : ℝ≥0 → ℝ)) MeasurableSpace.pi] A := by
    rw [← MoT.Pf.S17_N17_5a.comap_coe_halfPath]
    exact hA
  obtain ⟨G, hG, hGA⟩ := hA'
  have hD : MoT.Pf.S17_N17_5b.D 0 = wiener := by
    unfold MoT.Pf.S17_N17_5b.D
    have hd : MoT.Pf.S17_N17_5b.driftP 0 = id := by
      funext w
      ext t
      simp [MoT.Pf.S17_N17_5b.driftP]
    rw [hd, Measure.map_id, ← MoT.Pf.S17_N17_5a.lev_wiener_eq]
  have key := MoT.Pf.S17_N17_5b.strong_markov 0 (-(a : ℝ))
    (A := G.indicator 1) (measurable_one.indicator hG) hH
  rw [← MoT.Pf.S17_N17_5a.lev_wiener_eq,
    Measure.restrict_eq_self_of_ae_mem (ae_hits_level a), hD] at key
  have he : (fun w => G.indicator (1 : (ℝ≥0 → ℝ) → ℝ≥0∞)
      (MoT.Pf.S17_N17_5b.stop 0 (-(a : ℝ)) w)) =
      (Stop a ⁻¹' A).indicator 1 := by
    funext w
    rw [← stop_coe, ← hGA]
    rfl
  rw [he, lintegral_indicator_one (measurable_stop a hA)] at key
  have hh : wiener H = wiener (Post a ⁻¹' H) := by
    calc wiener H = (wiener.map (Post a)) H := by rw [map_post]
      _ = wiener (Post a ⁻¹' H) := Measure.map_apply (measurable_post a) hH
  rw [hh] at key
  rw [← key, ← lintegral_indicator_one ((measurable_stop a hA).inter
    (measurable_post a hH))]
  apply lintegral_congr
  intro w
  rw [congrFun he w]
  by_cases ha : Stop a w ∈ A <;> by_cases hh : Post a w ∈ H <;>
    simp [indicator, ha, hh]

lemma hit_value {a : ℝ≥0} {w : C(ℝ≥0, ℝ)}
    (hw : w ∈ MoT.Pf.S17_N17_5b.hits 0 (-(a : ℝ))) : w (Hit a w) = -(a : ℝ) := by
  simpa only [MoT.Pf.S17_N17_5b.driftP, ContinuousMap.coe_mk, zero_mul, add_zero]
    using MoT.Pf.S17_N17_5b.hit_mem hw

lemma hit_stop_ae {a b : ℝ≥0} (hab : a ≤ b) :
    ∀ᵐ w ∂wiener, Hit a (Stop b w) = Hit a w := by
  filter_upwards [hit_eq_time_ae a, hit_eq_time_ae b, ae_unbounded_below,
    ae_hits_level a] with w ha hb hn hw
  have hle : Hit a w ≤ Hit b w := by
    rw [ha, hb]
    exact monotone_time (fun r => hn (-(r : ℝ))) hab
  have hval : Stop b w (Hit a w) = -(a : ℝ) := by
    change w (min (Hit a w) (Hit b w)) = _
    rw [min_eq_left hle]
    exact hit_value hw
  have hs : Stop b w ∈ MoT.Pf.S17_N17_5b.hits 0 (-(a : ℝ)) :=
    ⟨Hit a w, by simpa [MoT.Pf.S17_N17_5b.driftP] using hval⟩
  apply le_antisymm
  · apply csInf_le (OrderBot.bddBelow _)
    simpa [MoT.Pf.S17_N17_5b.driftP] using hval
  · have hval' := hit_value hs
    have ht : Hit a w ≤ min (Hit a (Stop b w)) (Hit b w) := by
      apply csInf_le (OrderBot.bddBelow _)
      simpa [MoT.Pf.S17_N17_5b.driftP, Stop] using hval'
    exact ht.trans (min_le_left _ _)

#print axioms indep_stop_post
#print axioms hit_increment_ae
#print axioms hit_stop_ae

end CriticalFK.P32.Passage
