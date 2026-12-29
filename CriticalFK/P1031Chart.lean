import CriticalFK.P470Corr
import InteractingSLE.Spec.Sec6.ConformalGrowth

/-! P1031: the selected chart of a region which corresponds under a chart to a region with a chart. Only the open disk is used, so nothing is
assumed on the geometry in which the region was born. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P1031
open S05
open S04 (DiskAut autMap)

variable {W U U' : Set ℂ} {F F' h : ℂ → ℂ}

/-- The chart of the image, read in the chart `h`. -/
theorem back_chart (hh : IsComponentChart W h) (hW : U ⊆ W) (hF : IsComponentChart U F) (hU' : U' ⊆ IGBlueprint.D) (e : U = h '' U') :
    IsComponentChart U' (fun z => inverseChart h (F z)) := by
  have hin : ∀ z ∈ IGBlueprint.D, F z ∈ W := fun z hz => hW (hF.2.mapsTo hz)
  refine ⟨(P104.inverse_diff hh).comp hF.1 hin, fun z hz => ?_, fun z hz w hw he => ?_, fun y hy => ?_⟩
  · have h1 := hF.2.mapsTo hz
    rw [e] at h1
    obtain ⟨u, hu, eu⟩ := h1
    have h2 := P112.inv_spec hh (hin z hz)
    show inverseChart h (F z) ∈ U'
    rwa [hh.2.injOn h2.1 (hU' hu) (h2.2.trans eu.symm)]
  · have h1 := congrArg h he
    simp only at h1
    rw [(P112.inv_spec hh (hin z hz)).2, (P112.inv_spec hh (hin w hw)).2] at h1
    exact hF.2.injOn hz hw h1
  · obtain ⟨z, hz, ez⟩ := hF.2.surjOn (e ▸ mem_image_of_mem h hy : h y ∈ U)
    have h2 := P112.inv_spec hh (hin z hz)
    exact ⟨z, hz, hh.2.injOn h2.1 (hU' hy) (h2.2.trans ez)⟩

/-- **The selected chart is genuine** as soon as there is one. -/
theorem selected_chart (h : IsComponentChart U F) (hU : U ⊆ IGBlueprint.D) : IsComponentChart U (componentChart U) := by
  have hUo : IsOpen U := h.2.image_eq ▸ QuantumZipper.CA.isOpen_image_of_injOn Metric.isOpen_ball h.1 h.2.injOn Metric.isOpen_ball Subset.rfl
  have hUc : IsConnected U := h.2.image_eq ▸ (Metric.isConnected_ball one_pos).image F h.1.continuousOn
  have hs : IsSimplyConnected U := InteractingSLE.isSimplyConnected_of_isConformalBijection Metric.isOpen_ball ⟨h.1, h.2⟩
    InteractingSLE.Sec6.isSimplyConnected_unitBall
  have hp : rationalPoint (firstProbe U) ∈ U := by
    classical
    have h := P112.exists_probe hUo hUc.nonempty
    unfold firstProbe
    rw [dite_eq_left h]
    exact Nat.find_spec h
  have hne : U ≠ univ := fun h => by
    have := hU (h ▸ mem_univ (1 : ℂ))
    simp [IGBlueprint.D] at this
  obtain ⟨f, hf, hf0, hd⟩ := InteractingSLE.exists_isConformalBijection_ball_onto hUo hUc hs hne hp
  have hex : ∃ f : ℂ → ℂ, IsComponentChart U f ∧ f 0 = rationalPoint (firstProbe U) ∧ (deriv f 0).im = 0 ∧ 0 < (deriv f 0).re :=
    ⟨f, ⟨hf.1, hf.2⟩, hf0, (Complex.pos_iff.1 hd).2.symm, (Complex.pos_iff.1 hd).1⟩
  have e : componentChart U = radialExtension hex.choose := dite_eq_left hex
  have hE := P112.radial_ball hex.choose
  have hc := hex.choose_spec.1
  rw [e]
  exact ⟨hc.1.congr hE, hc.2.congr hE.symm⟩

/-- `P470.chart_comp` on the open disk. -/
theorem open_comp (hh : IsComponentChart W h) (hF : IsComponentChart U F) (hF' : IsComponentChart U' F')
    (hU' : U' ⊆ IGBlueprint.D) (e : U = h '' U') : ∃ θ : DiskAut, ∀ z ∈ IGBlueprint.D, F (autMap θ z) = h (F' z) := by
  have hin : ∀ z ∈ IGBlueprint.D, h (F' z) ∈ U := fun z hz => e ▸ mem_image_of_mem _ (hF'.2.mapsTo hz)
  have hd : DifferentiableOn ℂ (fun z => inverseChart F (h (F' z))) (Metric.ball 0 1) :=
    (P104.inverse_diff hF).comp (hh.1.comp hF'.1 fun z hz => hU' (hF'.2.mapsTo hz)) hin
  have hb : BijOn (fun z => inverseChart F (h (F' z))) (Metric.ball 0 1) (Metric.ball 0 1) := by
    refine ⟨fun z hz => (P112.inv_spec hF (hin z hz)).1, fun z hz w hw he => ?_, fun y hy => ?_⟩
    · have h1 := congrArg F he
      simp only at h1
      rw [(P112.inv_spec hF (hin z hz)).2, (P112.inv_spec hF (hin w hw)).2] at h1
      exact hF'.2.injOn hz hw (hh.2.injOn (hU' (hF'.2.mapsTo hz)) (hU' (hF'.2.mapsTo hw)) h1)
    · have h1 := hF.2.mapsTo hy
      rw [e] at h1
      obtain ⟨u, hu, eu⟩ := h1
      obtain ⟨z, hz, rfl⟩ := hF'.2.surjOn hu
      exact ⟨z, hz, hF.2.injOn (P112.inv_spec hF (hin z hz)).1 hy ((P112.inv_spec hF (hin z hz)).2.trans eu)⟩
  obtain ⟨θ, hθ⟩ := P100.exists_aut_ball hd hb
  exact ⟨θ, fun z hz => by rw [← hθ hz]; exact (P112.inv_spec hF (hin z hz)).2⟩

/-- **The lengths of corresponding regions**: `D'` is the disk of the region `W` of `D`, and `U'` is carried onto `U` by the chart of `W`. -/
theorem length_eq {D : S04.DiskState} (hh : IsComponentChart W h) (hWD : W ⊆ IGBlueprint.D) (hW : U ⊆ W) (hF : IsComponentChart U F)
    (hU' : U' ⊆ IGBlueprint.D) (e : U = h '' U') (hf : P470.FineD (pulledDisk 2 D F)) :
    ((pulledDisk 2 D F).2.2 : Measure ℂ) univ =
      ((pulledDisk 2 (pulledDisk 2 D h) (componentChart U')).2.2 : Measure ℂ) univ := by
  have hF' := selected_chart (back_chart hh hW hF hU' e) hU'
  obtain ⟨θ, hθ⟩ := open_comp hh hF hF' hU' e
  have ch := P104.comp_conf hh hWD
  have cF := P104.comp_conf hF (hW.trans hWD)
  have cF' := P104.comp_conf hF' hU'
  refine P470.fine_len (θ := θ) hf ?_
  change unitField 2 (pulledDisk 2 (pulledDisk 2 D h) (componentChart U')) = chg 2 dWin (autMap θ) (unitField 2 (pulledDisk 2 D F))
  rw [P104.unit_pulled 2 _ cF', P104.unit_pulled 2 D ch, P104.unit_pulled 2 D cF, chg_comp 2 ch cF', chg_comp 2 cF (P88.conf_aut θ)]
  exact S03S2.chg_congr' 2 (fun z hz => (hθ z (mem_ball_zero_iff.2 (P88.mem_disk.1 hz))).symm) _

end CriticalFK.P1031
