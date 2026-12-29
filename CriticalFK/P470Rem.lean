import CriticalFK.P470Len
import CriticalFK.P470Kern
import CriticalFK.P104Post
import CriticalFK.P104Cont
import CriticalFK.P158Geo
import CriticalFK.P229Frontier

/-! P470, part 16: the canonical field of the remaining disk at `γ = 2`, without any regularity of its boundary: it corresponds under links and
is right continuous in time (`P104Post`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT Metric
open scoped ENNReal NNReal
namespace CriticalFK.P470
open S05 S07 S11 S44
open S04 (DiskAut autMap)
open P112 (Cht Marks)
open P100 (Fine2 Cuts state)
open P104 (cn canon area mk1 mk1_eq cap comp_conf unit_pulled NChart ptsD)

/-- The area of the disk of a component: the area of the parent on the component, read in the inverse chart. -/
theorem area_inv {D : S04.DiskState} (H : P158.Fine D) {U : Set ℂ} {F : ℂ → ℂ} (hF : IsComponentChart U F) (hU : U ⊆ IGBlueprint.D) :
    ((pulledDisk 2 D F).2.1 : Measure ℂ) = ((D.2.1 : Measure ℂ).restrict U).map (inverseChart F) := by
  obtain ⟨K, e⟩ := P158.fine_pulled H hF hU
  have hc := comp_conf hF hU
  have hO : IsOpen U := hF.2.image_eq ▸ QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hF.1 hF.2.injOn isOpen_ball Subset.rfl
  have hloc := P47.criticalChaos_local (unitField 2 (pulledDisk 2 D F))
  have h0 : ((pulledDisk 2 D F).2.1 : Measure ℂ) (points dWin)ᶜ = 0 := by rw [K.2]; exact hloc.1
  have hfm : AEMeasurable F ((pulledDisk 2 D F).2.1 : Measure ℂ) := P53.aemeasurable_on_support h0 hc.diff.continuousOn
  have hg : AEMeasurable (inverseChart F) (((pulledDisk 2 D F).2.1 : Measure ℂ).map F) := by
    rw [e]; exact (P104.inverse_diff hF).continuousOn.aemeasurable hO.measurableSet
  rw [← e, AEMeasurable.map_map_of_aemeasurable hg hfm]
  refine (Measure.map_id.symm).trans (Measure.map_congr ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
  have hz' : z ∈ IGBlueprint.D := by rw [P104.ball_eq, ← ptsD]; exact not_not.1 hz
  have h2 := P112.inv_spec hF (hF.2.mapsTo hz')
  exact (hF.2.injOn h2.1 hz' h2.2).symm

theorem area_pos {D : S04.DiskState} (H : P158.Fine D) {O : Set ℂ} (h1 : O ⊆ points dWin) (h2 : IsOpen O) (h3 : O.Nonempty) :
    (D.2.1 : Measure ℂ) O ≠ 0 := by
  rw [H.2]; exact (H.1.2.1.2.2 O h2 h1 h3).ne'

variable {d d' : MarkedD} {g g' : Geometry}

theorem target_is (hd : Marks d) (hg : Fine2 g) (s : ℝ≥0) :
    IsComponentChart (targetComponent d g s) (componentChart (targetComponent d g s)) ∧ targetComponent d g s ⊆ IGBlueprint.D :=
  have h := P100.target_chart hd hg.gen s
  ⟨⟨h.diff, h.bij⟩, P100.target_sub d g hd hg.fair s⟩

/-- The canonical field of the remaining disk, by its chart. -/
theorem cn_state (hd : Marks d) (hg : Fine2 g) (H : P158.Fine d.1.1) (s : ℝ≥0) :
    cn 2 (state 2 d g s) = canon 2 (chg 2 dWin (componentChart (targetComponent d g s)) (unitField 2 d.1.1))
      (((d.1.1.2.1 : Measure ℂ).restrict (targetComponent d g s)).map (inverseChart (componentChart (targetComponent d g s)))) (state 2 d g s).2 := by
  obtain ⟨h1, h2⟩ := target_is hd hg s
  unfold cn
  rw [mk1_eq (P229.state_marks hd hg.gen s).1]
  have e1 : unitField 2 (state 2 d g s).1.1 = chg 2 dWin (componentChart (targetComponent d g s)) (unitField 2 d.1.1) :=
    unit_pulled 2 d.1.1 (comp_conf h1 h2)
  have e2 : area (state 2 d g s) = _ := area_inv H h1 h2
  rw [e1, e2]

/-- The area of the remaining disk is finite, not zero, on the open disk. -/
theorem area_state (hd : Marks d) (hg : Fine2 g) (H : P158.Fine d.1.1) (s : ℝ≥0) :
    area (state 2 d g s) ≠ 0 ∧ ∀ᵐ z ∂area (state 2 d g s), ‖z‖ < 1 := by
  obtain ⟨h1, h2⟩ := target_is hd hg s
  obtain ⟨K, -⟩ := P158.fine_pulled H h1 h2
  refine ⟨fun h0 => area_pos K (O := points dWin) Subset.rfl dWin.isOpen ⟨0, by rw [ptsD]; exact mem_ball_self one_pos⟩ ?_, ?_⟩
  · show area (state 2 d g s) _ = 0; rw [h0]; rfl
  · have h0 : ((pulledDisk 2 d.1.1 (componentChart (targetComponent d g s))).2.1 : Measure ℂ) (points dWin)ᶜ = 0 := by
      rw [K.2]; exact (P47.criticalChaos_local _).1
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
    exact mem_ball_zero_iff.1 (ptsD ▸ not_not.1 hz)

section Link
variable {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {x₀ : ℝ≥0} {X X' : ℝ≥0∞}

/-- **The remaining disks correspond.** -/
theorem link_cn (P : Par f φ d d' g g' x₀ X X') (hy : f d'.2 = d.2) (H : P158.Fine d.1.1) (H' : P158.Fine d'.1.1) {s : ℝ≥0} (hs : x₀ ≤ s)
    (hs' : (s : ℝ≥0∞) < X) : cn 2 (state 2 d g s) = cn 2 (state 2 d' g' (φ s)) := by
  set U := targetComponent d g s
  set U' := targetComponent d' g' (φ s)
  have hU : U = f '' U' := P.dom s hs hs'
  have hF := P100.target_chart P.marks P.fin.gen s
  have hF' := P100.target_chart P.marks' P.fin'.gen (φ s)
  obtain ⟨h1, h2⟩ := target_is P.marks P.fin s
  obtain ⟨h1', h2'⟩ := target_is P.marks' P.fin' (φ s)
  obtain ⟨θ, hθ⟩ := chart_comp P.cht hF hF' h2' hU.symm
  have hW := P100.target_sub d g P.marks P.fin.fair x₀
  have hu : unitField 2 (state 2 d' g' (φ s)).1.1 = chg 2 dWin (autMap θ) (unitField 2 (state 2 d g s).1.1) :=
    field_comp P.cht hW hF h2 hF' h2' P.field hθ
  obtain ⟨-, m2, m3, -, -⟩ := P229.state_marks P.marks P.fin.gen s
  obtain ⟨m1', m2', -, -, -⟩ := P229.state_marks P.marks' P.fin'.gen (φ s)
  have ht : autMap θ (state 2 d' g' (φ s)).2 = (state 2 d g s).2 := by
    refine m3 _ (P88.autMap_circle θ m1') ?_
    rw [hθ _ m1'.le, m2', hy]
  have hfc : IsComponentChart (targetComponent d g x₀) f := ⟨P.cht.diff, P.cht.bij⟩
  -- the area of `d'` is the area of `d` read by `f`
  have ha : (d'.1.1.2.1 : Measure ℂ).map f = (d.1.1.2.1 : Measure ℂ).restrict (targetComponent d g x₀) := by
    obtain ⟨K, e⟩ := P158.fine_pulled H hfc hW
    rw [← e, K.2, H'.2, unit_pulled 2 _ (comp_conf hfc hW), P.field]
  have hfm : AEMeasurable f (d'.1.1.2.1 : Measure ℂ) := by
    refine P53.aemeasurable_on_support ?_ (comp_conf hfc hW).diff.continuousOn
    rw [H'.2]; exact (P47.criticalChaos_local _).1
  have hO := hF.uo
  have hO' := hF'.uo
  have hi : AEMeasurable (inverseChart (componentChart U)) ((d.1.1.2.1 : Measure ℂ).restrict U) :=
    (P104.inverse_diff h1).continuousOn.aemeasurable hO.measurableSet
  have hi' : AEMeasurable (inverseChart (componentChart U')) ((d'.1.1.2.1 : Measure ℂ).restrict U') :=
    (P104.inverse_diff h1').continuousOn.aemeasurable hO'.measurableSet
  have hUW : U ⊆ targetComponent d g x₀ := target_anti d g hs
  have hr : ((d'.1.1.2.1 : Measure ℂ).restrict U').map f = (d.1.1.2.1 : Measure ℂ).restrict U := by
    have e1 : (d.1.1.2.1 : Measure ℂ).restrict U = ((d'.1.1.2.1 : Measure ℂ).map f).restrict U := by
      rw [ha, Measure.restrict_restrict hO.measurableSet, inter_eq_left.2 hUW]
    rw [e1]
    refine Measure.ext fun B hB => ?_
    rw [Measure.restrict_apply hB, Measure.map_apply_of_aemeasurable hfm (hB.inter hO.measurableSet),
      Measure.map_apply_of_aemeasurable hfm.restrict hB, Measure.restrict_apply' hO'.measurableSet]
    refine measure_congr ?_
    have h0 : (d'.1.1.2.1 : Measure ℂ) (points dWin)ᶜ = 0 := by rw [H'.2]; exact (P47.criticalChaos_local _).1
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
    have hz' : z ∈ IGBlueprint.D := by rw [P104.ball_eq, ← ptsD]; exact not_not.1 hz
    refine propext ⟨fun k => ⟨k.1, ?_⟩, fun k => ⟨k.1, ?_⟩⟩
    · show f z ∈ U; rw [hU]; exact mem_image_of_mem f k.2
    · have h3 : f z ∈ f '' U' := by rw [← hU]; exact k.2
      obtain ⟨w, hw, e⟩ := h3
      rwa [P.injD hz' (P100.mem_D.1 (h2' hw)).le e.symm]
  have harea : (area (state 2 d' g' (φ s))).map (autMap θ) = area (state 2 d g s) := by
    have e1 : area (state 2 d' g' (φ s)) = _ := area_inv H' h1' h2'
    have e2 : area (state 2 d g s) = _ := area_inv H h1 h2
    rw [e1, e2, ← hr, AEMeasurable.map_map_of_aemeasurable (P88.measurable_autMap θ).aemeasurable hi',
      AEMeasurable.map_map_of_aemeasurable (by rw [hr]; exact hi) hfm.restrict]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem hO'.measurableSet] with z hz
    have k1 := P112.inv_spec h1' hz
    have k2 := P112.inv_spec h1 (show f z ∈ U by rw [hU]; exact mem_image_of_mem f hz)
    refine h1.2.injOn ?_ k2.1 ?_
    · exact P100.aut_ball θ k1.1
    · show componentChart U (autMap θ (inverseChart (componentChart U') z)) = _
      rw [hθ _ (mem_ball_zero_iff.1 k1.1).le, k1.2]; exact k2.2.symm
  unfold cn
  rw [mk1_eq (P229.state_marks P.marks P.fin.gen s).1, mk1_eq m1', hu]
  obtain ⟨n1, n2⟩ := area_state P.marks' P.fin' H' (φ s)
  have hfin : IsFiniteMeasure (area (state 2 d' g' (φ s))) := by unfold P104.area; infer_instance
  have := P104.canon_aut 2 θ m1' (unitField 2 (state 2 d g s).1.1) n1 n2
  rw [harea, ht] at this
  exact this.symm

end Link

/-- **Right continuity of the canonical field of the remaining disk.** -/
theorem cn_tendsto (hd : Marks d) (hg : Fine2 g) (H : P158.Fine d.1.1) {s : ℝ≥0} {sn : ℕ → ℝ≥0} (hs : Tendsto sn atTop (𝓝 s)) (hle : ∀ n, s ≤ sn n)
    (φ : HTest) : Tendsto (fun n => cn 2 (state 2 d g (sn n)) φ) atTop (𝓝 (cn 2 (state 2 d g s) φ)) := by
  have hy : ‖d.2‖ = 1 := hd.2.1
  have ht := fun s => P112.target_spec hd hg.fair.1 s
  obtain ⟨⟨ε, hε, k1, k2⟩, k3⟩ := P104.fill hg.fair.1 hd.1 hy hd.2.2 hs (ht s) fun n => ht (sn n)
  set U := targetComponent d g s with hUdef
  set Un : ℕ → Set ℂ := fun n => targetComponent d g (sn n) with hUndef
  have hsub : ∀ n, Un n ⊆ U := fun n => target_anti d g (hle n)
  have hM := fun s => P229.state_marks hd hg.gen s
  have hI := fun s => target_is hd hg s
  have hO := fun s => (P100.target_chart hd hg.gen s).uo
  have hUD := (hI s).2
  have hUne : U.Nonempty := ⟨_, (hI s).1.2.mapsTo (show (0 : ℂ) ∈ IGBlueprint.D from mem_ball_self one_pos)⟩
  have hpr := P112.exists_probe (hO s) hUne
  have hw := P104.probe_mem hpr
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, cap d.2 ε ⊆ Un n ∧ rationalPoint (firstProbe U) ∈ Un n := by
    obtain ⟨V, hV, hev⟩ := k3 _ hw
    exact eventually_atTop.1 (k2.and (hev.mono fun n hn => hn (mem_of_mem_nhds hV)))
  have key : ∀ r : ℝ≥0, NChart (componentChart (targetComponent d g r)) (inverseChart (componentChart (targetComponent d g r)))
      (targetComponent d g r) (rationalPoint (firstProbe (targetComponent d g r))) ∧
        ContinuousOn (componentChart (targetComponent d g r)) (closedBall 0 1) := fun r =>
    P104.chart_normal (P103.good_target d hg.fair.1 r) (hI r).1
  obtain ⟨q1, q2⟩ := key s
  have r1 : ∀ n, NChart (componentChart (Un (n + N))) (inverseChart (componentChart (Un (n + N)))) (Un (n + N)) (rationalPoint (firstProbe U)) :=
    fun n => by
      have h1 := (key (sn (n + N))).1
      rwa [P104.probe_eq (hsub (n + N)) hpr (hN _ (Nat.le_add_left N n)).2] at h1
  have hfill : ∀ q ∈ U, ∃ V ∈ 𝓝 q, ∀ᶠ n in atTop, V ⊆ Un (n + N) := fun q hq => by
    obtain ⟨V, hV, hev⟩ := k3 q hq
    exact ⟨V, hV, (tendsto_add_atTop_nat N).eventually hev⟩
  have c1 := P104.chart_tendsto q1 r1 hUD (fun n => hsub _) hfill
  have c2 : ∀ q ∈ U, Tendsto (fun n => inverseChart (componentChart (Un (n + N))) q) atTop (𝓝 (inverseChart (componentChart U) q)) := fun q hq =>
    P104.inverse_tendsto q1 r1 hfill c1 hq
  have C1 := q1.cap hUD hε hy k1
  have C2 := fun n => (r1 n).cap ((hsub _).trans hUD) hε hy (hN _ (Nat.le_add_left N n)).1
  have e1 : (state 2 d g s).2 = P104.tip (componentChart U) (inverseChart (componentChart U)) d.2 ε :=
    (C1.ext_iff q2 (fun _ _ => rfl) (hM s).1).1 (hM s).2.1
  have e2 : ∀ n, (state 2 d g (sn (n + N))).2 = P104.tip (componentChart (Un (n + N))) (inverseChart (componentChart (Un (n + N)))) d.2 ε := fun n =>
    ((C2 n).ext_iff (key (sn (n + N))).2 (fun _ _ => rfl) (hM _).1).1 (hM _).2.1
  have c3 : Tendsto (fun n => (state 2 d g (sn (n + N))).2) atTop (𝓝 (state 2 d g s).2) := by
    rw [e1]; simp only [e2]
    exact P104.tip_tendsto C1 (.of_forall C2) (.of_forall fun n => by rw [(r1 n).zero, q1.zero]) fun q hq => c2 q (k1 hq)
  set μ := (d.1.1.2.1 : Measure ℂ)
  have hev : ∀ q ∈ U, ∀ᶠ n in atTop, q ∈ Un (n + N) := fun q hq => by
    obtain ⟨V, hV, h1⟩ := hfill q hq
    exact h1.mono fun n hn => hn (mem_of_mem_nhds hV)
  have hmu : ∀ {W : Set ℂ} {F : ℂ → ℂ}, IsOpen W → IsComponentChart W F → AEMeasurable (inverseChart F) (μ.restrict W) := fun hW hF =>
    (P104.inverse_diff hF).continuousOn.aemeasurable hW.measurableSet
  obtain ⟨g1, g2⟩ := P104.gauge_conv (μ := μ) (Un := fun n => Un (n + N)) (fun n => (hO _).measurableSet) (hO s).measurableSet (fun n => hsub _) hev
    (area_pos H (by rw [ptsD, ← P104.ball_eq]; exact hUD) (hO s) hUne) (fun n => hmu (hO _) (hI (sn (n + N))).1) (hmu (hO s) (hI s).1)
    (fun q hq => mem_ball_zero_iff.1 (q1.right hq).1) c2 (hM s).1 c3
  have h1 := P104.canon_tendsto 2 (fn := fun n => componentChart (Un (n + N))) (f := componentChart U)
    (.of_forall fun n => comp_conf (hI _).1 (hI _).2)
    (comp_conf (hI s).1 hUD) c1 (.of_forall fun n => (hM _).1) (hM s).1 c3 g1 g2 (unitField 2 d.1.1) φ
  rw [← tendsto_add_atTop_iff_nat N, cn_state hd hg H]
  exact h1.congr fun n => by rw [cn_state hd hg H]

end CriticalFK.P470
