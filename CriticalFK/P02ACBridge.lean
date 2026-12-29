import CriticalFK.P02Restriction
import CriticalFK.S02StatementsMetric

/-! Equivalence of the pinned-cover and mean-zero-disk definitions of local AC. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

variable {U V W : Window}

theorem pinnedAC_iff_modulo_law (hVU : V ≤ U) (ρ : Test V)
    (hρ : (∫ z : ℂ, ρ z) = 1) (P : Measure (Fld U)) :
    S01.PinnedAC P V ρ ↔
      P.map (fun h => moduloConstants V (restrictField V h)) ≪
        S01.wholePlaneLaw.map (fun h => moduloConstants V (restrictField V h)) := by
  have hV := IGBlueprint.Lib.N2_3R.measurable_restrictField hVU
  have htop := IGBlueprint.Lib.N2_3R.measurable_restrictField (show V ≤ ⊤ from le_top)
  have he := modulo_law_ac_iff_centered ρ hρ (P.map (restrictField V))
    (S01.wholePlaneLaw.map (restrictField V))
  simp only [Measure.map_map measurable_moduloConstants hV,
    Measure.map_map measurable_moduloConstants htop,
    Measure.map_map (measurable_centered ρ) hV,
    Measure.map_map (measurable_centered ρ) htop, Function.comp_def] at he
  change (V ≤ U ∧ (∫ z : ℂ, ρ z) = 1 ∧ _) ↔ _
  exact ⟨fun hp => he.mpr hp.2.2, fun hp => ⟨hVU, hρ, he.mp hp⟩⟩

theorem modulo_law_restrict (hVW : V ≤ W)
    (μ ν : Measure (Fld W))
    (hac : μ.map (moduloConstants W) ≪ ν.map (moduloConstants W)) :
    μ.map (fun h => moduloConstants V (restrictField V h)) ≪
      ν.map (fun h => moduloConstants V (restrictField V h)) :=
  map_absolutelyContinuous_of_observation (moduloConstants W)
    (fun h => moduloConstants V (restrictField V h)) measurable_moduloConstants
    (measurable_moduloConstants.comp (IGBlueprint.Lib.N2_3R.measurable_restrictField hVW))
    (measurable_modulo_restrict hVW) μ ν hac

/-- This bridge has no upstream statement hypotheses. -/
theorem LocalACBridge_of : CriticalFK.S02.LocalACBridge := by
  intro Ω _ P _ U h hh
  constructor
  · intro hlocal
    refine ⟨hh, fun z hz => ?_⟩
    obtain ⟨W, ρ, hzW, hpin, _⟩ := (P40.D2_1_of U (P.map h)).mp hlocal z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp W.isOpen z hzW
    let V := disk z (ε / 2)
    have hclosed : Metric.closedBall z (ε / 2) ⊆ (W : Set ℂ) :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hVW : V ≤ W := Metric.ball_subset_closedBall.trans hclosed
    have hVU : V ≤ U := hVW.trans hpin.1
    have hw := (pinnedAC_iff_modulo_law hpin.1 ρ hpin.2.1 (P.map h)).mp hpin
    have hmW := IGBlueprint.Lib.N2_3R.measurable_restrictField hpin.1
    have hmT := IGBlueprint.Lib.N2_3R.measurable_restrictField (show W ≤ ⊤ from le_top)
    have hw' : ((P.map h).map (restrictField W)).map (moduloConstants W) ≪
        (S01.wholePlaneLaw.map (restrictField W)).map (moduloConstants W) := by
      simpa only [Measure.map_map measurable_moduloConstants hmW,
        Measure.map_map measurable_moduloConstants hmT, Function.comp_def] using hw
    have hv := modulo_law_restrict hVW _ _ hw'
    have hmV : Measurable (fun η : Fld W => moduloConstants V (restrictField V η)) :=
      measurable_moduloConstants.comp (IGBlueprint.Lib.N2_3R.measurable_restrictField hVW)
    rw [Measure.map_map hmV hmW, Measure.map_map hmV hmT] at hv
    simp only [Function.comp_def, restrictField_restrict hVW hpin.1,
      restrictField_restrict hVW (show W ≤ ⊤ from le_top)] at hv
    rw [Measure.map_map (g := fun η : Fld U => moduloConstants V (restrictField V η))
      (measurable_moduloConstants.comp (IGBlueprint.Lib.N2_3R.measurable_restrictField hVU)) hh] at hv
    refine ⟨ε / 2, by positivity, hclosed.trans hpin.1, S01.wholePlaneLaw,
      P40.ReferenceObjects_of.1, P40.ReferenceObjects_of.2.1, ?_⟩
    simpa only [Function.comp_def, restrictField_eq_restrictTo] using hv
  · intro hlocal
    apply (P40.D2_1_of U (P.map h)).mpr
    intro z hz
    obtain ⟨r, hr, hclosed, μ, hμprob, hμ, hac⟩ := hlocal.2 z hz
    let V := disk z r
    have hVU : V ≤ U := Metric.ball_subset_closedBall.trans hclosed
    obtain ⟨ρ, hρ⟩ := P40.exists_pin V ⟨z, Metric.mem_ball_self hr⟩
    have he := wholePlane_modulo_restrict_law V μ S01.wholePlaneLaw hμ
      P40.ReferenceObjects_of.2.1
    simp only [restrictField_eq_restrictTo] at he
    rw [he] at hac
    refine ⟨V, ρ, Metric.mem_ball_self hr, ?_, P40.measurable_pin_restrict hVU ρ⟩
    apply (pinnedAC_iff_modulo_law hVU ρ hρ (P.map h)).mpr
    rw [Measure.map_map (g := fun η : Fld U => moduloConstants V (restrictField V η))
      (measurable_moduloConstants.comp (IGBlueprint.Lib.N2_3R.measurable_restrictField hVU)) hh]
    simpa only [Function.comp_def, restrictField_eq_restrictTo] using hac

end CriticalFK.P02
