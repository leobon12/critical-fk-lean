import CriticalFK.P471PrefixInverse
import CriticalFK.P471CompletedShift
import CriticalFK.P470Read

/-! P757: the canonical field of the remaining disk along near targets with a common prefix: same domain, same field, same area; only the preimage of
the target moves, and it converges. Also the right continuity in time, with the weak hypotheses which are at hand here. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT Metric
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P757
open S05 P471
open P112 (Marks)
open P100 (Fine2 state)
open P104 (cn canon ctest GoodD area comp_conf)
open P470 (cn_state area_state area_pos target_is)
open LQGMetric (CoordJ pairJ)

variable {d : MarkedD} {g : Geometry}

theorem good_state (hd : Marks d) (hg : Fine2 g) (H : P158.Fine d.1.1) (s : ℝ≥0) : GoodD (state 2 d g s) := by
  obtain ⟨h1, h2⟩ := area_state hd hg H s
  refine ⟨(P229.state_marks hd hg.gen s).1, ?_, h1⟩
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h2] with z hz hc
  exact hc (by simpa using hz)

theorem post_some {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) (F : MarkedD → ℝ≥0∞) :
    postValue (pinchRun 2 d g) t F = F (state 2 d g (completeAt 2 d g t)) := by
  unfold postValue
  have e : (pinchRun 2 d g).remaining t = some (stateAt 2 d g (completeAt 2 d g t)) := ite_eq_left ht
  rw [e]; rfl

theorem post_ctest (hd : Marks d) (hg : Fine2 g) (H : P158.Fine d.1.1) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) :
    postValue (pinchRun 2 d g) t (ctest 2 Φ) = Φ (pairJ hWin (cn 2 (state 2 d g (completeAt 2 d g t)))) := by
  rw [post_some ht, P470.ctest_cn (good_state hd hg H _)]

/-- The preimages of the targets converge. -/
theorem target_tendsto (hd : Marks d) (hg : Fine2 g) {dn : ℕ → MarkedD} {gn : ℕ → Geometry} (hdn : ∀ n, Marks (dn n)) (hgn : ∀ n, Fine2 (gn n))
    (hy : Tendsto (fun n => (dn n).2) atTop (𝓝 d.2)) {r : ℝ≥0} {rn : ℕ → ℝ≥0}
    (hdom : ∀ᶠ n in atTop, targetComponent (dn n) (gn n) (rn n) = targetComponent d g r) :
    Tendsto (fun n => (state 2 (dn n) (gn n) (rn n)).2) atTop (𝓝 (state 2 d g r).2) := by
  set F := componentChart (targetComponent d g r)
  have hF : ContinuousOn F (closedBall 0 1) := (P104.chart_normal (P103.good_target d hg.fair.1 r) (target_is hd hg r).1).2
  have hn := fun n => P229.state_marks (hdn n) (hgn n).gen (rn n)
  have h1 : ∀ n, (state 2 (dn n) (gn n) (rn n)).2 ∈ sphere (0 : ℂ) 1 := fun n => mem_sphere_zero_iff_norm.2 (hn n).1
  refine (isCompact_sphere (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt (.of_forall h1) fun x hx hc => ?_
  refine (P229.state_marks hd hg.gen r).2.2.1 x (mem_sphere_zero_iff_norm.1 hx) ?_
  have k1 : 𝓝 x ⊓ map (fun n => (state 2 (dn n) (gn n) (rn n)).2) atTop ≤ 𝓝[closedBall 0 1] x :=
    inf_le_inf_left _ (le_principal_iff.2 (mem_map.2 (Filter.Eventually.of_forall fun n => sphere_subset_closedBall (h1 n))))
  have k2 := MapClusterPt.tendsto_comp' ((hF x (sphere_subset_closedBall hx)).tendsto.mono_left k1) hc
  have k3 : Tendsto (F ∘ fun n => (state 2 (dn n) (gn n) (rn n)).2) atTop (𝓝 d.2) := by
    refine hy.congr' ?_
    filter_upwards [hdom] with n e
    have := (hn n).2.1
    rw [e] at this; exact this.symm
  exact eq_of_nhds_neBot (ClusterPt.mono k2 k3)

/-- **The canonical fields of the remaining disks of near targets converge.** -/
theorem cn_near (hd : Marks d) (hg : Fine2 g) (H : P158.Fine d.1.1) {dn : ℕ → MarkedD} {gn : ℕ → Geometry} (hdn : ∀ n, Marks (dn n))
    (hgn : ∀ n, Fine2 (gn n)) (hf : ∀ n, (dn n).1.1 = d.1.1) (hy : Tendsto (fun n => (dn n).2) atTop (𝓝 d.2)) {r : ℝ≥0} {rn : ℕ → ℝ≥0}
    (hdom : ∀ᶠ n in atTop, targetComponent (dn n) (gn n) (rn n) = targetComponent d g r) (φ : HTest) :
    Tendsto (fun n => cn 2 (state 2 (dn n) (gn n) (rn n)) φ) atTop (𝓝 (cn 2 (state 2 d g r) φ)) := by
  have c3 := target_tendsto hd hg hdn hgn hy hdom
  set U := targetComponent d g r
  obtain ⟨hI, hUD⟩ := target_is hd hg r
  have hO := (P100.target_chart hd hg.gen r).uo
  have hUne : U.Nonempty := ⟨_, hI.2.mapsTo (show (0 : ℂ) ∈ IGBlueprint.D from mem_ball_self one_pos)⟩
  obtain ⟨q1, -⟩ := P104.chart_normal (P103.good_target d hg.fair.1 r) hI
  have hm : AEMeasurable (inverseChart (componentChart U)) ((d.1.1.2.1 : Measure ℂ).restrict U) :=
    (P104.inverse_diff hI).continuousOn.aemeasurable hO.measurableSet
  have n1 := (P229.state_marks hd hg.gen r).1
  have nn := fun n => (P229.state_marks (hdn n) (hgn n).gen (rn n)).1
  obtain ⟨g1, g2⟩ := P104.gauge_conv (μ := (d.1.1.2.1 : Measure ℂ)) (Un := fun _ => U) (U := U) (fun _ => hO.measurableSet) hO.measurableSet
    (fun _ => Subset.rfl) (fun p hp => .of_forall fun _ => hp) (area_pos H (by rw [P104.ptsD, ← P104.ball_eq]; exact hUD) hO hUne)
    (Gn := fun _ => inverseChart (componentChart U)) (fun _ => hm) hm
    (fun q hq => mem_ball_zero_iff.1 (q1.right hq).1) (fun _ _ => tendsto_const_nhds) n1 c3
  have hc : TendstoLocallyUniformlyOn (fun _ : ℕ => componentChart U) (componentChart U) atTop (ball 0 1) := fun u hu x _ =>
    ⟨_, self_mem_nhdsWithin, .of_forall fun _ y _ => refl_mem_uniformity hu⟩
  have h1 := P104.canon_tendsto 2 (fn := fun _ => componentChart U) (f := componentChart U) (.of_forall fun _ => comp_conf hI hUD)
    (comp_conf hI hUD) hc (.of_forall nn) n1 c3 g1 g2 (unitField 2 d.1.1) φ
  rw [cn_state hd hg H]
  refine h1.congr' ?_
  filter_upwards [hdom] with n e
  rw [cn_state (hdn n) (hgn n) (by rw [hf n]; exact H), e, hf n]

/-- **The tests of the remaining disk along near targets.** -/
theorem near_post (hd : Marks d) (hg : Fine2 g) (H : P158.Fine d.1.1) {dn : ℕ → MarkedD} {gn : ℕ → Geometry} (hdn : ∀ n, Marks (dn n))
    (hgn : ∀ n, Fine2 (gn n)) (hf : ∀ n, (dn n).1.1 = d.1.1) (hy : Tendsto (fun n => (dn n).2) atTop (𝓝 d.2)) {S t : ℝ≥0}
    (ht : (t : ℝ) < quantumClock 2 d g S)
    (hp : ∀ᶠ n in atTop, ∃ H : CommonPrefix d (dn n) g (gn n) S, ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 (dn n) (gn n) (H.time r))
    (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) :
    Tendsto (fun n => postValue (pinchRun 2 (dn n) (gn n)) t (ctest 2 Φ)) atTop (𝓝 (postValue (pinchRun 2 d g) t (ctest 2 Φ))) := by
  have hs : (t : ℝ≥0∞) < duration 2 d g :=
    (ENNReal.coe_lt_ofReal.2 ht).trans_le (le_iSup (fun r => ENNReal.ofReal (quantumClock 2 d g r)) S)
  rw [post_ctest hd hg H hs]
  have hdom : ∀ᶠ n in atTop, targetComponent (dn n) (gn n) (completeAt 2 (dn n) (gn n) t) = targetComponent d g (completeAt 2 d g t) := by
    filter_upwards [hp] with n hn
    obtain ⟨K, hK⟩ := hn
    rw [← K.complete hK ht]
    exact (K.domains _ (csInf_le (OrderBot.bddBelow _) ht)).symm
  have h1 := P104.pairJ_tendsto fun φ => cn_near hd hg H hdn hgn hf hy hdom φ
  refine ((ENNReal.continuous_coe.tendsto _).comp ((Φ.continuous.tendsto _).comp h1)).congr' ?_
  filter_upwards [hp] with n hn
  obtain ⟨K, hK⟩ := hn
  exact (post_ctest (hdn n) (hgn n) (by rw [hf n]; exact H) (K.before_lifetime hK ht) Φ).symm

/-- **Right continuity in time.** -/
theorem right_cn (hd : Marks d) (hg : Fine2 g) (H : P158.Fine d.1.1) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) {tn : ℕ → ℝ≥0}
    (hn : Tendsto tn atTop (𝓝 t)) (hle : ∀ n, t ≤ tn n) :
    Tendsto (fun n => pairJ hWin (cn 2 (state 2 d g (completeAt 2 d g (tn n))))) atTop
      (𝓝 (pairJ hWin (cn 2 (state 2 d g (completeAt 2 d g t))))) := by
  have h1 : Tendsto (fun n => ((tn n : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 (t : ℝ≥0∞)) := ENNReal.tendsto_coe.2 hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds ht))
  rw [← tendsto_add_atTop_iff_nat N]
  have h2 := P104.completeAt_tendsto ((tendsto_add_atTop_iff_nat N).2 hn) (fun n => hle _) ht fun n => hN _ (Nat.le_add_left N n)
  exact P104.pairJ_tendsto fun φ => P470.cn_tendsto hd hg H h2 (fun n => P103.completeAt_mono 2 d g (hle _) (hN _ (Nat.le_add_left N n))) φ

theorem right_post (hd : Marks d) (hg : Fine2 g) (H : P158.Fine d.1.1) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) {tn : ℕ → ℝ≥0}
    (hn : Tendsto tn atTop (𝓝 t)) (hle : ∀ n, t ≤ tn n) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) :
    Tendsto (fun n => postValue (pinchRun 2 d g) (tn n) (ctest 2 Φ)) atTop (𝓝 (postValue (pinchRun 2 d g) t (ctest 2 Φ))) := by
  rw [post_ctest hd hg H ht]
  refine ((ENNReal.continuous_coe.tendsto _).comp ((Φ.continuous.tendsto _).comp (right_cn hd hg H ht hn hle))).congr' ?_
  have h1 : Tendsto (fun n => ((tn n : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 (t : ℝ≥0∞)) := ENNReal.tendsto_coe.2 hn
  filter_upwards [h1.eventually (gt_mem_nhds ht)] with n hn
  exact (post_ctest hd hg H hn Φ).symm

end CriticalFK.P757
