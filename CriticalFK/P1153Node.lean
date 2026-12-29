import CriticalFK.P1153Match
import CriticalFK.P873Small
import CriticalFK.P873Node

/-! P1153: the matching holds at the sample from some size on; the unit `palmBlue`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1153
open S08 I01

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- Lifetime and path of a node. -/
abbrev life (v : S12.PrimaryNode) : ℝ≥0∞ := v.2.2.2.2.1
abbrev path (v : S12.PrimaryNode) : S12.SidePath := v.2.2.2.2.2.2.1

abbrev T (p : PrimaryData Ω) (j : ℕ) : ℝ := F05.peelingTime (p.scale j)

theorem T_atTop (hP : Tendsto p.scale atTop atTop) : Tendsto (T p) atTop atTop :=
  P873.peelingTime_atTop.comp hP

/-- Lifetime and path converge. -/
theorem node_parts (hP : Tendsto p.scale atTop atTop) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    (hn : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)
      atTop (𝓝 ((p.limit ω).tree a))) (hfin : life v ≠ ⊤) :
    (∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c) ∧
    Tendsto (fun j => ((requestTrace (p.finite j ω) a).length : ℝ) / T p j) atTop
      (𝓝 (life v).toReal) ∧
    ∀ δ : ℝ, 0 < δ → ∀ K : ℝ≥0, ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) a = some c →
      ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t, |(l t : ℝ) - t| ≤ δ) ∧
        ∀ t ≤ K, dist (callerPath (p.finite j ω).2.1 c (p.scale j) (l t)) (path v t) ≤ δ := by
  obtain ⟨h1, h2⟩ := P873.node_limit hv hn
  have hval : ∀ j c, finiteCaller (p.finite j ω) a = some c →
      Sum.elim (fun _ => v) id (finitePrimary (p.finite j ω) (p.scale j)
        (pairAreaUnit (p.scale j)) a) =
      callerNode (p.finite j ω).2.1 c (Encodable.encode a) (p.scale j) (pairAreaUnit (p.scale j)) := by
    intro j c hc
    simp only [finitePrimary, hc, Sum.elim_inr, id]
  refine ⟨h2, ?_, fun δ hδ K => ?_⟩
  · have hc : Continuous (fun v : S12.PrimaryNode => life v) := by fun_prop
    have h3 := (ENNReal.tendsto_toReal hfin).comp ((hc.tendsto v).comp h1)
    refine h3.congr' ?_
    filter_upwards [h2, hP.eventually_gt_atTop 1] with j ⟨c, hc⟩ hj
    simp only [Function.comp, hval j c hc]
    change (ENNReal.ofReal (((callerTrace (p.finite j ω).2.1 c).length : ℝ) / T p j)).toReal = _
    rw [show requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c by
      simp [requestTrace, hc]]
    exact ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) (P163.clock_pos hj).le)
  · have hc : Continuous (fun v : S12.PrimaryNode => path v) := by fun_prop
    have h3 := GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp ((hc.tendsto v).comp h1) δ hδ K
    filter_upwards [h3] with j ⟨l, h4, h5⟩ c hc
    refine ⟨l, h4, fun t ht => ?_⟩
    have := h5 t ht
    simp only [Function.comp, hval j c hc] at this
    exact this

/-- **The matching at the sample.** -/
theorem matched_ev (hP : Tendsto p.scale atTop atTop) {a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v)
    (hn : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)
      atTop (𝓝 ((p.limit ω).tree a))) (hfin : life v ≠ ⊤) (hb : RingBalance p ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ R, Matched (p.finite j ω) a (p.scale j) (G (path v))
      ((life v).toReal + 2).toNNReal ε R := by
  obtain ⟨h1, h2, h3⟩ := node_parts hP hv hn hfin
  set δ : ℝ := min (ε / 10) (1 / 2) with hδd
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ ε / 10 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  have h4 : ∀ᶠ j in atTop, 4 / p.scale j < ε / 2 :=
    ((tendsto_const_nhds (x := (4:ℝ))).div_atTop hP).eventually_lt_const (by positivity)
  have h5 : ∀ᶠ j in atTop, 1 / T p j ≤ δ :=
    (((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop hP)).eventually_lt_const hδ).mono
      fun _ h => h.le
  filter_upwards [h1, h2.eventually_lt_const (show (life v).toReal < (life v).toReal + 1 by linarith),
    h3 δ hδ ((life v).toReal + 2).toNNReal, h4, h5, hb a δ hδ, hP.eventually_gt_atTop 1]
    with j ⟨c, hc⟩ h2 h3 h4 h5 h6 h7
  obtain ⟨l, l1, l2⟩ := h3 c hc
  refine matched_one hc h7 hδ (by linarith) l1 h5 l2 ?_ h6
  rw [Real.coe_toNNReal _ (by positivity)]
  linarith

/-- Central blue length against the scale. -/
theorem blue_limit (hP : Tendsto p.scale atTop atTop) {v} (hv : (p.limit ω).tree [] = .inr v)
    (hn : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) [])
      atTop (𝓝 ((p.limit ω).tree []))) :
    Tendsto (fun j => (palmBlue (p.finite j ω) : ℝ) / p.scale j) atTop
      (𝓝 ((p.limit ω).perimeter [])) := by
  obtain ⟨h1, h2⟩ := P873.node_limit hv hn
  have hc1 : Continuous (fun v : S12.PrimaryNode => path v) := by fun_prop
  have hat : ContinuousAt (fun t => path v t) 0 := by
    have hr : ContinuousWithinAt (fun t => path v t) (Ioi 0) 0 := (path v).cadlag.1 0
    have h0 : Ici (0:ℝ≥0) = univ := by ext; simp
    rwa [continuousWithinAt_Ioi_iff_Ici, h0, continuousWithinAt_univ] at hr
  have hpath := P661.tendsto_eval ((hc1.tendsto _).comp h1) hat
  have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u 0 + u 1) := by fun_prop
  have hsum := (h0.tendsto _).comp hpath
  have hpv : (p.limit ω).perimeter [] = path v 0 0 + path v 0 1 := by
    simp [PrimaryLimit.perimeter, PrimaryLimit.node, hv]
  rw [hpv]
  have hup := hsum.add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hP)
  rw [add_zero] at hup
  have key : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) [] = some c ∧
      c.disk.filling.1 = palmBlue (p.finite j ω) := by
    filter_upwards [h2] with j ⟨c, hc⟩
    refine ⟨c, hc, ?_⟩
    unfold finiteCaller at hc
    obtain ⟨pair, hp, hc⟩ := Option.bind_eq_some_iff.mp hc
    cases Option.some.inj hc
    unfold embeddedCut at hp
    obtain ⟨q, hq, hp⟩ := Option.bind_eq_some_iff.mp hp
    split_ifs at hp with h
    cases Option.some.inj hp
    rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum hup ?_ ?_
  · filter_upwards [key, hP.eventually_gt_atTop 1] with j ⟨c, hc, he⟩ hj1
    rw [← he]; exact (P873.node_length hc hj1 _ v).1
  · filter_upwards [key, hP.eventually_gt_atTop 1] with j ⟨c, hc, he⟩ hj1
    rw [← he]; exact (P873.node_length hc hj1 _ v).2

end CriticalFK.P1153
