import CriticalFK.P1905
import CriticalFK.P475Late
import CriticalFK.P465Null

/-! P2005, part 1: **the pieces which one critical cut cuts off are dense in the disk.** Every point is separated from the target after a finite time
(`P475.cut_late`), and the path has area 0 (`P465.Good.path_null`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2005
open S44 S05
open P472 (rds rds_meas same_of_rds)

/-- Almost every geometry is one of a good field with bounded pockets, up to `Same`. -/
theorem ae_real (h2 : Q13_trunk) (h3 : Q13_loops) (h1 : CritMap_exists) :
    ∀ᵐ g ∂critLaw, ∃ h g₀, (P465.Good h g₀ ∧ P475.Bdd h) ∧ P114.Same g g₀ := by
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hp := critLaw_prob
  have h0 : ∀ᵐ h ∂zeroLaw, P465.Good h (crit h) ∧ P475.Bdd h := (P465.ae_good ⟨P201.U6_1a_new.1, P201.U6_1a_new.2.1⟩ h1 h2 h3).and (P475.ae_bdd h2)
  obtain ⟨Z, hZ, mZ, zZ⟩ := exists_measurable_superset_of_null (ae_iff.1 h0)
  have hm : Measurable (rds ∘ crit) := rds_meas.comp measurable_crit
  have hN := P225.null_image hm mZ.compl (critLaw.map rds)
  have hfull : ∀ᵐ y ∂critLaw.map rds, y ∈ (rds ∘ crit) '' Zᶜ := by
    have e : critLaw.map rds = zeroLaw.map (rds ∘ crit) := by unfold critLaw; rw [Measure.map_map rds_meas measurable_crit]
    rw [ae_iff]
    change (critLaw.map rds) ((rds ∘ crit) '' Zᶜ)ᶜ = 0
    rw [e] at hN ⊢
    rw [Measure.map_apply₀ hm.aemeasurable hN.compl]
    refine measure_mono_null (fun h hh => ?_) zZ
    by_contra k
    exact hh ⟨h, k, rfl⟩
  have hst : ∀ᵐ g ∂critLaw, Steady g := ae_critLaw measurableSet_steady.nullMeasurableSet (ae_of_all _ steady_crit)
  filter_upwards [ae_of_ae_map rds_meas.aemeasurable hfull, hst] with g ⟨h, hh, e⟩ hs
  exact ⟨h, crit h, by by_contra k; exact hh (hZ k), same_of_rds e.symm hs (steady_crit h)⟩

/-- Every open part of the disk meets a piece. -/
def Fills (p : S07.CutSample) : Prop := ∀ O : Set ℂ, IsOpen O → (O ∩ IGBlueprint.D).Nonempty →
  ∃ n x, rawCut 2 p.1 p.2 n = some x ∧ (O ∩ x.chart '' IGBlueprint.D).Nonempty

theorem component_same {d : MarkedD} {g g' : Geometry} (e : P114.Same g g') (s : ℝ≥0) : targetComponent d g s = targetComponent d g' s := by
  have h1 : IsTargetComponent d g s = IsTargetComponent d g' s := by
    funext U; unfold IsTargetComponent complementAt; rw [P1905.trace_same e]
  unfold targetComponent
  simp only [h1]

theorem fills_of {d : MarkedD} {g g₀ : Geometry} {h : HField} (hd : P112.Marks d) (hg : P100.Fair g) (G : P465.Good h g₀) (hB : P475.Bdd h)
    (e : P114.Same g g₀) : Fills (d, g) := by
  intro O hO hne
  have hD : IsOpen (O ∩ IGBlueprint.D) := hO.inter Metric.isOpen_ball
  have h0 : volume (range (parentTrace d g) ∩ IGBlueprint.D) = 0 := by
    rw [P1905.trace_same e]; exact G.path_null (x := d.1.2) (y := d.2) hd
  obtain ⟨w, hw, hoff⟩ : ∃ w ∈ O ∩ IGBlueprint.D, w ∉ range (parentTrace d g) := by
    by_contra k
    push Not at k
    exact (hD.measure_pos volume hne).ne' (measure_mono_null
      (show O ∩ IGBlueprint.D ⊆ range (parentTrace d g) ∩ IGBlueprint.D from fun w hw => ⟨k w hw, hw.2⟩) h0)
  obtain ⟨T, hT⟩ := P475.cut_late (x := d.1.2) (y := d.2) G hB hd hw.2
  have hwt : w ∉ targetComponent d g T := by rw [component_same e]; exact hT T le_rfl
  have hbf : birthTime d g w < ⊤ := (iInf_le (fun s : {s : ℝ≥0 // w ∉ targetComponent d g s} => (s.val : ℝ≥0∞)) ⟨T, hwt⟩).trans_lt ENNReal.coe_lt_top
  have hwc : w ∈ complementAt d g (birthTime d g w).toNNReal := by
    refine ⟨hw.2, ?_⟩
    rintro ⟨s, -, hs⟩
    exact hoff ⟨s, hs⟩
  have hwU : w ∈ bornRegion d g w := mem_connectedComponentIn hwc
  have hc : P100.Cuts d g w := ⟨hw.2, hbf, hwU, fun k => P212.not_mem_birth hd hg.1 hbf (k ▸ hwU)⟩
  have hr := hc.raw hd hg 2
  refine ⟨_, _, hr, w, hw.1, ?_⟩
  have h1 := (P100.raw_iff.1 hr).1
  rw [show (P100.recd 2 d g (rationalPoint (firstProbe (bornRegion d g w)))).chart '' IGBlueprint.D =
    bornRegion d g (rationalPoint (firstProbe (bornRegion d g w))) from (h1.chart hd hg).bij.image_eq, hc.region_eq hd hg (hc.probe hd hg)]
  exact hwU

/-- **Almost every critical cut fills its disk.** -/
theorem fills_mix (h2 : Q13_trunk) (h3 : Q13_loops) (h1 : CritMap_exists) {σ : Measure (ℝ × ℝ)} (hσ : SplitLaw σ) : ∀ᵐ p ∂cutMix σ, Fills p := by
  filter_upwards [P472.ae_geo (ae_real h2 h3 h1) hσ, P472.ae_geo (critLaw_fair h1) hσ,
    P472.ae_disk P472.marks_meas (fun z hz => P472.marks_J hz) hσ] with p ⟨h, g₀, ⟨G, hB⟩, e⟩ hg hd
  exact fills_of hd hg G hB e

end CriticalFK.P2005
