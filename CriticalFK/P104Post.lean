import CriticalFK.P104Geo
import CriticalFK.P104Rep
import CriticalFK.P104Conv
import CriticalFK.P104Target

/-! P104: the canonical field of the remaining disk is right-continuous in the quantum time. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT Metric
open scoped NNReal ENNReal
namespace CriticalFK.P104
open MoT.Anc6 (toStrip ofStrip)
open MoT.For (diskSeed)
open S05
open P103 (Tame)
open S04 (compactify uncayley diskState)

/-! ### The disk of a component -/

theorem conf_comp : Conf compactify quantumStrip dWin := P88.conf_cayley.comp S06O2.conf_exp

theorem comp_log {z : ℂ} (hz : z ∈ points dWin) : compactify (Complex.log (uncayley z)) = z := by
  have h1 : uncayley z ≠ 0 := fun h0 => by
    have h2 : 0 < (uncayley z).im := P88.conf_uncayley.maps hz
    rw [h0] at h2; exact lt_irrefl _ h2
  show S04.cayley (Complex.exp _) = z
  rw [Complex.exp_log h1, P88.cayley_uncayley (P88.ne_one_of (P88.mem_disk.1 hz))]

theorem unit_pulled (γ : ℝ) (d : S04.DiskState) {F : ℂ → ℂ} (hF : Conf F dWin dWin) :
    unitField γ (pulledDisk γ d F) = chg γ dWin F (unitField γ d) := by
  show chg γ dWin (fun z => Complex.log (uncayley z)) (chg γ quantumStrip (F ∘ compactify) (unitField γ d)) = _
  rw [chg_comp γ (hF.comp conf_comp) conf_strip]
  exact S03S2.chg_congr' γ (fun z hz => congrArg F (comp_log hz)) _

/-- The area of the parent on the unit disk. -/
def parentArea (γ : ℝ) (u : S04.DiskField) : Measure ℂ := (ENNReal.ofReal (2 * (2 - γ)))⁻¹ • qArea γ u

theorem comp_conf {U : Set ℂ} {F : ℂ → ℂ} (h : IsComponentChart U F) (hU : U ⊆ IGBlueprint.D) : Conf F dWin dWin := by
  rw [ball_eq] at hU
  obtain ⟨h1, h2⟩ := h
  rw [ball_eq] at h1 h2
  refine ⟨by rw [ptsD]; exact h1, by rw [ptsD]; exact h2.injOn, by rw [ptsD]; exact fun z hz => hU (h2.mapsTo hz)⟩

/-- **The area of the disk of a component** is the parent area on the component, read in the inverse chart. -/
theorem area_pulled {γ : ℝ} (h : S04.Subcritical γ) (d : S04.DiskState) (hu : Sk03.AreaGood γ (unitField γ d))
    [IsFiniteMeasure (parentArea γ (unitField γ d))] {U : Set ℂ} {F : ℂ → ℂ} (hF : IsComponentChart U F) (hU : U ⊆ IGBlueprint.D) :
    ((pulledDisk γ d F).2.1 : Measure ℂ) = ((parentArea γ (unitField γ d)).restrict U).map (inverseChart F) := by
  have hγ := P90.sub_mem h
  have hc := comp_conf hF hU
  have hO : IsOpen U := hF.2.image_eq ▸ QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hF.1 hF.2.injOn isOpen_ball Subset.rfl
  have hg : AEMeasurable (inverseChart F) ((parentArea γ (unitField γ d)).restrict U) :=
    (inverse_diff hF).continuousOn.aemeasurable hO.measurableSet
  set f' : S04.StripField := chg γ quantumStrip (F ∘ compactify) (unitField γ d)
  have e : (S04.stripArea γ f').map compactify = ((parentArea γ (unitField γ d)).restrict U).map (inverseChart F) := by
    have e1 : S04.stripArea γ f' = (ENNReal.ofReal (2 * (2 - γ)))⁻¹ • qArea γ f' := by unfold S04.stripArea; rw [ite_eq_right h.2.ne]; rfl
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply P91.measurable_compactify hB, Measure.map_apply_of_aemeasurable hg hB, Measure.restrict_apply' hO.measurableSet, e1]
    unfold parentArea
    rw [Measure.smul_apply, Measure.smul_apply, S13R1.qArea_inter,
      (S03A4.area_chart hγ hu (hc.comp conf_comp)).2 _ inter_subset_right ((P91.measurable_compactify hB).inter quantumStrip.isOpen.measurableSet)]
    congr 2
    ext p; constructor
    · rintro ⟨w, ⟨hw, hwS⟩, rfl⟩
      have h1 : compactify w ∈ IGBlueprint.D := by rw [ball_eq, ← ptsD]; exact conf_comp.maps hwS
      have h2 : F (compactify w) ∈ U := hF.2.mapsTo h1
      obtain ⟨h3, h4⟩ := P103.inverseChart_spec hF.2 h2
      refine ⟨?_, h2⟩
      show inverseChart F (F (compactify w)) ∈ B
      rw [hF.2.injOn h3 h1 h4]; exact hw
    · rintro ⟨hp, hpU⟩
      obtain ⟨h3, h4⟩ := P103.inverseChart_spec hF.2 hpU
      have h5 : inverseChart F p ∈ points dWin := by rw [ptsD, ← ball_eq]; exact h3
      refine ⟨Complex.log (uncayley (inverseChart F p)), ⟨?_, conf_strip.maps h5⟩, ?_⟩
      · show compactify _ ∈ B; rw [comp_log h5]; exact hp
      · show F (compactify _) = p; rw [comp_log h5, h4]
  have hfin : IsFiniteMeasure ((S04.stripArea γ f').map compactify) := by rw [e]; infer_instance
  show (S04.finiteVersion ((S04.stripArea γ f').map compactify) : Measure ℂ) = _
  rw [P91.finiteVersion_coe, e]

/-! ### The clock -/

theorem completeAt_tendsto {γ : ℝ} {d : MarkedD} {g : Geometry} {t : ℝ≥0} {tn : ℕ → ℝ≥0} (ht : Tendsto tn atTop (𝓝 t)) (hle : ∀ n, t ≤ tn n)
    (hs : (t : ℝ≥0∞) < duration γ d g) (hsn : ∀ n, (tn n : ℝ≥0∞) < duration γ d g) :
    Tendsto (fun n => completeAt γ d g (tn n)) atTop (𝓝 (completeAt γ d g t)) := by
  obtain ⟨u, hu⟩ := lt_iSup_iff.1 hs
  have hu' : (t : ℝ) < quantumClock γ d g u := by
    rw [ENNReal.ofReal, ENNReal.coe_lt_coe] at hu; exact Real.lt_toNNReal_iff_coe_lt.1 hu
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (P103.completeAt_mono γ d g (hle n) (hsn n)), fun a ha => ?_⟩
  obtain ⟨v, hv, hva⟩ := (csInf_lt_iff (OrderBot.bddBelow _) ⟨u, hu'⟩).1 (show sInf {s | (t : ℝ) < quantumClock γ d g s} < a from ha)
  have h1 : Tendsto (fun n => (tn n : ℝ)) atTop (𝓝 (t : ℝ)) := (NNReal.continuous_coe.tendsto t).comp ht
  filter_upwards [h1.eventually (gt_mem_nhds hv)] with n hn
  exact (csInf_le (s := {s : ℝ≥0 | ((tn n : ℝ≥0) : ℝ) < quantumClock γ d g s}) (OrderBot.bddBelow _) hn).trans_lt hva

/-! ### Convergence -/

/-- The facts of one remaining component which are used. -/
structure CompData (γ : ℝ) (p : MarkedD × Geometry) (t : ℝ≥0) (c : Component S05.D) : Prop where
  surv : (t : ℝ≥0∞) < duration γ p.1 p.2
  chart : c.chart = componentChart (targetComponent p.1 p.2 (completeAt γ p.1 p.2 t))
  isChart : IsComponentChart (targetComponent p.1 p.2 (completeAt γ p.1 p.2 t)) c.chart
  disk : c.disk.1 = pulledDisk γ p.1.1.1 c.chart
  unit : ‖c.target‖ = 1
  land : c.chart c.target = p.1.2

theorem CompData.target {γ : ℝ} {p : MarkedD × Geometry} {t : ℝ≥0} {c : Component S05.D} (H : CompData γ p t c) :
    IsTargetComponent p.1 p.2 (completeAt γ p.1 p.2 t) (targetComponent p.1 p.2 (completeAt γ p.1 p.2 t)) := by
  rcases P103.target_cases p.1 p.2 (completeAt γ p.1 p.2 t) with h | h
  · exact h
  · have := H.isChart.2.mapsTo (show (0 : ℂ) ∈ IGBlueprint.D from mem_ball_self one_pos)
    rw [h] at this; exact this.elim

variable {γ : ℝ} {p : MarkedD × Geometry}

theorem CompData.sub {t : ℝ≥0} {c : Component S05.D} (hg : Tame p.2) (H : CompData γ p t c) :
    IsOpen (targetComponent p.1 p.2 (completeAt γ p.1 p.2 t)) ∧ targetComponent p.1 p.2 (completeAt γ p.1 p.2 t) ⊆ IGBlueprint.D := by
  obtain ⟨h1, -, h3⟩ := target_open hg H.target.1
  exact ⟨h1, fun z hz => (h3 hz).1⟩

theorem CompData.canon {t : ℝ≥0} {c : Component S05.D} (h : S04.Subcritical γ) (hg : Tame p.2) (hu : Sk03.AreaGood γ (unitField γ p.1.1.1))
    [IsFiniteMeasure (parentArea γ (unitField γ p.1.1.1))] (H : CompData γ p t c) :
    canonD γ (c.disk, c.target) = P104.canon γ (chg γ dWin c.chart (unitField γ p.1.1.1))
      (((parentArea γ (unitField γ p.1.1.1)).restrict (targetComponent p.1 p.2 (completeAt γ p.1 p.2 t))).map (inverseChart c.chart)) c.target := by
  have h1 := (H.sub hg).2
  have h2 : area (c.disk, c.target) = _ := (congrArg (fun d : S04.DiskState => (d.2.1 : Measure ℂ)) H.disk).trans (area_pulled h p.1.1.1 hu H.isChart h1)
  unfold canonD
  rw [h2]
  show P104.canon γ (unitField γ c.disk.1) _ _ = _
  rw [H.disk, unit_pulled γ _ (comp_conf H.isChart h1)]

/-- **Right continuity of the canonical field.** -/
theorem post_tendsto (h : S04.Subcritical γ) (hg : Tame p.2) (hu : Sk03.AreaGood γ (unitField γ p.1.1.1))
    [IsFiniteMeasure (parentArea γ (unitField γ p.1.1.1))]
    (hpos : ∀ O ⊆ points dWin, IsOpen O → O.Nonempty → parentArea γ (unitField γ p.1.1.1) O ≠ 0)
    (hx : ‖p.1.1.2‖ = 1) (hy : ‖p.1.2‖ = 1) (hxy : p.1.1.2 ≠ p.1.2) {t : ℝ≥0} {tn : ℕ → ℝ≥0} (ht : Tendsto tn atTop (𝓝 t)) (hle : ∀ n, t ≤ tn n)
    {c : Component S05.D} {cn : ℕ → Component S05.D} (H : CompData γ p t c) (Hn : ∀ n, CompData γ p (tn n) (cn n)) (φ : HTest) :
    Tendsto (fun n => canonD γ ((cn n).disk, (cn n).target) φ) atTop (𝓝 (canonD γ (c.disk, c.target) φ)) := by
  have hs := completeAt_tendsto ht hle H.surv fun n => (Hn n).surv
  obtain ⟨⟨ε, hε, k1, k2⟩, k3⟩ := fill hg hx hy hxy hs H.target fun n => (Hn n).target
  set U := targetComponent p.1 p.2 (completeAt γ p.1 p.2 t) with hUdef
  set Un : ℕ → Set ℂ := fun n => targetComponent p.1 p.2 (completeAt γ p.1 p.2 (tn n)) with hUndef
  have hsub : ∀ n, Un n ⊆ U := fun n => P103.target_antitone p.1 p.2 (P103.completeAt_mono γ p.1 p.2 (hle n) (Hn n).surv)
  obtain ⟨hUo, hUD⟩ := H.sub hg
  have hUn := fun n => (Hn n).sub hg
  have hUne : U.Nonempty := ⟨_, H.isChart.2.mapsTo (show (0 : ℂ) ∈ IGBlueprint.D from mem_ball_self one_pos)⟩
  have hpr := P112.exists_probe hUo hUne
  have hw := probe_mem hpr
  -- from some index on, the base point and the cap are in the component
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, cap p.1.2 ε ⊆ Un n ∧ rationalPoint (firstProbe U) ∈ Un n := by
    obtain ⟨V, hV, hev⟩ := k3 _ hw
    exact eventually_atTop.1 (k2.and (hev.mono fun n hn => hn (mem_of_mem_nhds hV)))
  have key : ∀ {s : ℝ≥0} {b : Component S05.D}, CompData γ p s b →
      NChart b.chart (inverseChart b.chart) (targetComponent p.1 p.2 (completeAt γ p.1 p.2 s))
        (rationalPoint (firstProbe (targetComponent p.1 p.2 (completeAt γ p.1 p.2 s)))) ∧ ContinuousOn b.chart (closedBall 0 1) := fun {s b} B => by
    have h1 := B.isChart
    rw [B.chart] at h1 ⊢
    exact chart_normal (P103.good_target p.1 hg _) h1
  obtain ⟨q1, q2⟩ := key H
  have r1 : ∀ n, NChart (cn (n + N)).chart (inverseChart (cn (n + N)).chart) (Un (n + N)) (rationalPoint (firstProbe U)) := fun n => by
    have h1 := (key (Hn (n + N))).1
    rwa [probe_eq (hsub (n + N)) hpr (hN _ (Nat.le_add_left N n)).2] at h1
  have hfill : ∀ q ∈ U, ∃ V ∈ 𝓝 q, ∀ᶠ n in atTop, V ⊆ Un (n + N) := fun q hq => by
    obtain ⟨V, hV, hev⟩ := k3 q hq
    exact ⟨V, hV, (tendsto_add_atTop_nat N).eventually hev⟩
  have c1 := chart_tendsto q1 r1 hUD (fun n => hsub _) hfill
  have c2 : ∀ q ∈ U, Tendsto (fun n => inverseChart (cn (n + N)).chart q) atTop (𝓝 (inverseChart c.chart q)) := fun q hq =>
    inverse_tendsto q1 r1 hfill c1 hq
  have C1 := q1.cap hUD hε hy k1
  have C2 := fun n => (r1 n).cap ((hsub _).trans hUD) hε hy (hN _ (Nat.le_add_left N n)).1
  have e1 : c.target = tip c.chart (inverseChart c.chart) p.1.2 ε := (C1.ext_iff q2 (fun _ _ => rfl) H.unit).1 H.land
  have e2 : ∀ n, (cn (n + N)).target = tip (cn (n + N)).chart (inverseChart (cn (n + N)).chart) p.1.2 ε := fun n =>
    ((C2 n).ext_iff (key (Hn (n + N))).2 (fun _ _ => rfl) (Hn _).unit).1 (Hn _).land
  have c3 : Tendsto (fun n => (cn (n + N)).target) atTop (𝓝 c.target) := by
    rw [e1]; simp only [e2]
    exact tip_tendsto C1 (.of_forall C2) (.of_forall fun n => by rw [(r1 n).zero, q1.zero]) fun q hq => c2 q (k1 hq)
  set μ := parentArea γ (unitField γ p.1.1.1)
  have hev : ∀ q ∈ U, ∀ᶠ n in atTop, q ∈ Un (n + N) := fun q hq => by
    obtain ⟨V, hV, h1⟩ := hfill q hq
    exact h1.mono fun n hn => hn (mem_of_mem_nhds hV)
  have hmu : ∀ {W : Set ℂ} {F : ℂ → ℂ}, IsOpen W → IsComponentChart W F → AEMeasurable (inverseChart F) (μ.restrict W) := fun hW hF =>
    (inverse_diff hF).continuousOn.aemeasurable hW.measurableSet
  obtain ⟨g1, g2⟩ := gauge_conv (μ := μ) (Un := fun n => Un (n + N)) (fun n => (hUn _).1.measurableSet) hUo.measurableSet (fun n => hsub _) hev
    (hpos U (by rw [ptsD, ← ball_eq]; exact hUD) hUo hUne) (fun n => hmu (hUn _).1 (Hn (n + N)).isChart) (hmu hUo H.isChart)
    (fun q hq => mem_ball_zero_iff.1 (q1.right hq).1) c2 H.unit c3
  have h1 := canon_tendsto γ (fn := fun n => (cn (n + N)).chart) (f := c.chart) (.of_forall fun n => comp_conf (Hn _).isChart (hUn _).2)
    (comp_conf H.isChart hUD) c1 (.of_forall fun n => (Hn _).unit) H.unit c3 g1 g2 (unitField γ p.1.1.1) φ
  rw [← tendsto_add_atTop_iff_nat N, H.canon h hg hu]
  exact h1.congr fun n => by rw [(Hn (n + N)).canon h hg hu]

end CriticalFK.P104
