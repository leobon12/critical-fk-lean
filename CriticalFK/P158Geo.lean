import CriticalFK.P54PathwiseCharts
import CriticalFK.P104Post
import MoT.S03F4D
import CriticalFK.P107Geo
import CriticalFK.P47LocalConvergence
import CriticalFK.P54AreaLocal
import CriticalFK.P51Locality
import CriticalFK.P149ChildSeparation
import CriticalFK.S07DefsSigned

/-! The area of a cut disk is the area of the parent on the cut component, for one field and
all charts at once. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P158
open S01 S05 S07

/-- Goodness of the field passes to every chart. -/
theorem good_chart {U V : Window} {f : ℂ → ℂ} (hf : MoT.ConfOnto f V U) {h : Fld U}
    (H : P47.CriticalGood h) : P47.CriticalGood (MoT.chg 2 V f h) := by
  have hs := P54.sequenceLimit_chart hf H
  have he := P53.criticalChaos_eq hs
  refine ⟨by rw [he]; exact hs, ⟨P47.criticalChaos_local _, ?_, ?_⟩, fun n =>
    P54.areaGood_charge_two hf.conf (P47.nearParameter_mem _) (H.2.2 n)⟩
  all_goals
    have hm := P54.criticalChaos_chart hf H
    have hloc := P47.criticalChaos_local (MoT.chg 2 V f h)
    have hfm := P53.aemeasurable_on_support hloc.1 hf.1.continuousOn
  · intro z
    by_cases hz : z ∈ points V
    · have h1 : criticalChaos h {f z} = 0 := H.2.1.2.1 _
      rw [← hm, Measure.map_apply_of_aemeasurable hfm (measurableSet_singleton _)] at h1
      exact measure_mono_null (fun w hw => by rw [mem_singleton_iff.1 hw]; rfl) h1
    · exact measure_mono_null (singleton_subset_iff.2 hz) hloc.1
  · intro W hW hWV hne
    have ho : IsOpen (f '' W) := MoT.S03A4.conf_opn hf.conf W hWV hW
    have h1 : 0 < criticalChaos h (f '' W) :=
      H.2.1.2.2 _ ho ((image_mono hWV).trans hf.2.image_eq.subset) (hne.image f)
    rw [← hm, Measure.map_apply_of_aemeasurable hfm ho.measurableSet] at h1
    refine h1.trans_le ?_
    calc _ ≤ criticalChaos (MoT.chg 2 V f h) (W ∪ (points V)ᶜ) := by
          refine measure_mono fun w ⟨x, hx, hxw⟩ => ?_
          by_cases hw : w ∈ points V
          · exact Or.inl (hf.2.injOn (hWV hx) hw hxw ▸ hx)
          · exact Or.inr hw
      _ ≤ _ := (measure_union_le _ _).trans_eq (by rw [hloc.1, add_zero])

/-- A disk state whose field is good and whose area is the area of the field on the unit disk. -/
def Fine (d : S04.DiskState) : Prop :=
  P47.CriticalGood (unitField 2 d) ∧ (d.2.1 : Measure ℂ) = criticalChaos (unitField 2 d)

theorem ontoD : MoT.ConfOnto (fun z => Complex.log (S04.uncayley z)) dWin quantumStrip := by
  refine ⟨P104.conf_strip.diff, P104.conf_strip.maps, P104.conf_strip.inj, fun u hu => ?_⟩
  exact ⟨S04.compactify u, P107.conf_compactify.maps hu, P107.expand_compactify hu⟩

theorem ontoS : MoT.ConfOnto S04.compactify quantumStrip dWin := by
  refine ⟨P107.conf_compactify.diff, P107.conf_compactify.maps, P107.conf_compactify.inj, fun u hu => ?_⟩
  exact ⟨Complex.log (S04.uncayley u), P104.conf_strip.maps hu, P107.compactify_expand hu⟩

/-- The state read from a good field on the strip with finite area. -/
theorem fine_state {h : S04.StripField} (H : P47.CriticalGood h)
    (hfin : IsFiniteMeasure ((criticalChaos h).map S04.compactify)) :
    Fine (S04.diskState 2 h) := by
  have hc := P54.criticalChaos_chart ontoD H
  refine ⟨good_chart ontoD H, ?_⟩
  change ((S04.finiteVersion ((S04.stripArea 2 h).map S04.compactify) : FiniteMeasure ℂ) : Measure ℂ) = _
  have e : S04.stripArea 2 h = criticalChaos h := ite_eq_left rfl
  rw [e, P91.finiteVersion_coe]
  change _ = criticalChaos (MoT.chg 2 dWin (fun z => Complex.log (S04.uncayley z)) h)
  have hloc := P47.criticalChaos_local (MoT.chg 2 dWin (fun z => Complex.log (S04.uncayley z)) h)
  rw [← hc, AEMeasurable.map_map_of_aemeasurable P91.measurable_compactify.aemeasurable
    (P53.aemeasurable_on_support hloc.1 ontoD.1.continuousOn)]
  calc _ = (criticalChaos (MoT.chg 2 dWin (fun z => Complex.log (S04.uncayley z)) h)).map id :=
        Measure.map_congr (by
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 hloc.1] with z hz
          exact P107.compactify_expand (not_not.1 hz))
    _ = _ := Measure.map_id

/-- **The area of a cut disk**, for every chart of every component. -/
theorem fine_pulled {d : S04.DiskState} (H : Fine d) {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsComponentChart U f) (hU : U ⊆ IGBlueprint.D) :
    Fine (pulledDisk 2 d f) ∧
      ((pulledDisk 2 d f).2.1 : Measure ℂ).map f = (d.2.1 : Measure ℂ).restrict U := by
  have hc : MoT.Conf f dWin dWin := P104.comp_conf hf hU
  have hD : points dWin = IGBlueprint.D := by rw [P104.ptsD, P104.ball_eq]
  have hO : IsOpen U := by
    rw [← hf.2.image_eq, ← hD]; exact MoT.S03A4.conf_opn hc _ subset_rfl dWin.isOpen
  let W : Window := ⟨U, hO⟩
  have hW : W ≤ dWin := fun z hz => by
    change z ∈ points dWin; rw [hD]; exact hU hz
  have hfw : MoT.ConfOnto f dWin W := ⟨hc.diff, by rw [hD]; exact hf.2⟩
  have hr : P47.CriticalGood (restrictField W (unitField 2 d)) := by
    have hid : MoT.Conf id W dWin := ⟨differentiableOn_id, injOn_id _, fun z hz => hW hz⟩
    refine ⟨?_, ?_, fun n => ?_⟩
    · rw [P47.criticalChaos_restrict hW H.1]
      exact P51.sequenceLimit_restrict hW H.1.1 (.of_forall fun n => (H.1.2.2 n).lim)
    · rw [P47.criticalChaos_restrict hW H.1]; exact P54.goodChaos_restrict hW H.1.2.1
    · rw [← MoT.S03S2.chg_incl (nearParameter (chaosSubsequence n)) hW]
      exact (MoT.S03A4.area_chart (P47.nearParameter_mem _) (H.1.2.2 n) hid).1
  have hu : unitField 2 (pulledDisk 2 d f) = MoT.chg 2 dWin f (unitField 2 d) := P104.unit_pulled 2 d hc
  have hrest : MoT.chg 2 dWin f (restrictField W (unitField 2 d)) = MoT.chg 2 dWin f (unitField 2 d) :=
    MoT.S03S2.chg_rest 2 hfw.conf hW _
  have hg : P47.CriticalGood (MoT.chg 2 dWin f (unitField 2 d)) := hrest ▸ good_chart hfw hr
  have ha : (criticalChaos (MoT.chg 2 dWin f (unitField 2 d))).map f =
      (criticalChaos (unitField 2 d)).restrict U := by
    have := P54.criticalChaos_chart hfw hr
    rw [hrest, P47.criticalChaos_restrict hW H.1] at this
    exact this
  -- the state itself
  have hg' : P47.CriticalGood (MoT.chg 2 quantumStrip (f ∘ S04.compactify) (unitField 2 d)) := by
    have h1 := good_chart ontoS hg
    rwa [MoT.chg_comp 2 hc P107.conf_compactify] at h1
  have hloc := P47.criticalChaos_local (MoT.chg 2 dWin f (unitField 2 d))
  have hfm := P53.aemeasurable_on_support hloc.1 hc.diff.continuousOn
  have hfin : IsFiniteMeasure (criticalChaos (MoT.chg 2 dWin f (unitField 2 d))) := by
    have h1 : (criticalChaos (MoT.chg 2 dWin f (unitField 2 d))).map f univ < ⊤ := by
      rw [ha, ← H.2]; exact measure_lt_top _ _
    rw [Measure.map_apply_of_aemeasurable hfm MeasurableSet.univ] at h1
    exact ⟨h1⟩
  have hm : (criticalChaos (MoT.chg 2 quantumStrip (f ∘ S04.compactify) (unitField 2 d))).map
      S04.compactify = criticalChaos (MoT.chg 2 dWin f (unitField 2 d)) := by
    rw [← MoT.chg_comp 2 hc P107.conf_compactify]
    exact P54.criticalChaos_chart ontoS hg
  have hF : Fine (pulledDisk 2 d f) := fine_state hg' (by rw [hm]; exact hfin)
  refine ⟨hF, ?_⟩
  rw [hF.2, hu, ha, H.2]

/-! ### The cut disks of one branch -/

/-- The state read through the constant map does not depend on the parent. -/
theorem junk_state (d d' : S04.DiskState) :
    pulledDisk 2 d (fun _ => 0) = pulledDisk 2 d' (fun _ => 0) := by
  have key : ∀ d d' : S04.DiskState, ∀ k : Fld quantumStrip,
      PullAdd ((fun _ : ℂ => (0 : ℂ)) ∘ S04.compactify) (MoT.corr 2 ((fun _ : ℂ => (0 : ℂ)) ∘ S04.compactify))
        (unitField 2 d) k → False := by
    intro d _ k hk
    have hne : (points quantumStrip).Nonempty :=
      ⟨_, P104.conf_strip.maps (show (0 : ℂ) ∈ points dWin by
        rw [P104.ptsD]; exact Metric.mem_ball_self one_pos)⟩
    obtain ⟨b, hb⟩ := MoT.S03F4.exists_unit hne
    obtain ⟨ψ, -, h2, -⟩ := hk b
    have h0 : ∀ z, b z = 0 := by
      intro z
      by_cases hz : z ∈ points quantumStrip
      · rw [← h2 z hz]
        have : deriv ((fun _ : ℂ => (0 : ℂ)) ∘ S04.compactify) z = 0 := deriv_const z (0 : ℂ)
        rw [this]; simp
      · exact image_eq_zero_of_notMem_tsupport fun h => hz (b.tsupport_subset h)
    simp [h0] at hb
  have e : MoT.chg 2 quantumStrip ((fun _ : ℂ => (0 : ℂ)) ∘ S04.compactify) (unitField 2 d) =
      MoT.chg 2 quantumStrip ((fun _ : ℂ => (0 : ℂ)) ∘ S04.compactify) (unitField 2 d') := by
    unfold MoT.chg pullAdd
    congr 1
    funext k
    exact propext ⟨fun h => (key d d' k h).elim, fun h => (key d' d k h).elim⟩
  unfold pulledDisk; rw [e]

/-- A canonical chart is a genuine chart, or zero. -/
theorem chart_cases (U : Set ℂ) :
    IsComponentChart U (componentChart U) ∨ componentChart U = fun _ => 0 := by
  unfold componentChart
  split_ifs with h
  · exact Or.inl ⟨h.choose_spec.1.1.congr (P112.radial_ball _),
      h.choose_spec.1.2.congr (P112.radial_ball _).symm⟩
  · exact Or.inr rfl

/-- What is known of the child with index `n`. -/
theorem child_data {p : CutSample} {n : ℕ} {ch : PinchDisk S05.D}
    (h : (cutReadout 2 p).exploration.offspring n = some ch) :
    (IsComponentChart (bornRegion p.1 p.2 (rationalPoint n)) ch.chart ∨ ch.chart = fun _ => 0) ∧
    bornRegion p.1 p.2 (rationalPoint n) ⊆ IGBlueprint.D ∧
    ch.disk.1 = pulledDisk 2 p.1.1.1 ch.chart := by
  change (rawCut 2 p.1 p.2 n).map (pinchChild 2 p.1 p.2) = some ch at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := P149.rawCut_component_data hc
  have e : c.chart = componentChart (bornRegion p.1 p.2 (rationalPoint n)) := h1.2.2.2.2
  refine ⟨?_, (P112.comp_sub (P149.bornRegion_component h1.2.1)).trans sdiff_subset, ?_⟩
  · change IsComponentChart _ c.chart ∨ c.chart = _
    rw [e]; exact chart_cases _
  · change c.disk.1 = pulledDisk 2 p.1.1.1 c.chart
    unfold rawCut at hc
    dsimp only at hc
    split_ifs at hc
    all_goals rw [← Option.some.inj hc]

theorem child_disjoint {p : CutSample} {n m : ℕ} {ch ch' : PinchDisk S05.D}
    (h : (cutReadout 2 p).exploration.offspring n = some ch)
    (h' : (cutReadout 2 p).exploration.offspring m = some ch') (hnm : n ≠ m) :
    Disjoint (bornRegion p.1 p.2 (rationalPoint n)) (bornRegion p.1 p.2 (rationalPoint m)) := by
  change (rawCut 2 p.1 p.2 n).map (pinchChild 2 p.1 p.2) = some ch at h
  change (rawCut 2 p.1 p.2 m).map (pinchChild 2 p.1 p.2) = some ch' at h'
  obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c', hc', -⟩ := Option.map_eq_some_iff.mp h'
  exact P149.rawCut_regions_disjoint hc hc' hnm

end CriticalFK.P158
