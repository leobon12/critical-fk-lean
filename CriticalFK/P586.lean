import CriticalFK.P586Finite
import CriticalFK.P404Main
import CriticalFK.P510
import CriticalFK.P572

/-! P586: choosing the phase and the grid for the actual retained event. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
namespace CriticalFK.P586
open I01

/-- The coefficient of `V/R` is chosen before the scale ratio and the experiment.
The two independent averages leave at least half of the lifted probability. -/
theorem RetainedProbability_actual_of : CriticalFK.I01.RetainedProbability_actual := by
  obtain ⟨slope, hslope, hgrid⟩ := P404.RepresentativeGridBound_of
  obtain ⟨R₁, hR₁, hgrid⟩ := hgrid (1/4) (by norm_num)
  refine ⟨slope, hslope, R₁, ?_⟩
  intro C c₀ _ _ c buffers s interval hbuffers hs hf hR
  obtain ⟨base, t₀, _, _, hgrid⟩ := hgrid c.shellRatio hR
  refine ⟨base, ?_⟩
  intro h K η α hw tolerance
  obtain ⟨a, b, ha, _, hbounds⟩ :=
    P510.AddressScaleBounds_of c s hs c.shellRatio (hR₁.trans hR)
  have hp := (tendsto_rpow_atTop ha).comp hs.2.1
  have hphase := hw.2.2.2.2.eventually
    (eventually_le_nhds (show (0 : ℝ≥0∞) < 1/4 by norm_num))
  filter_upwards [hbounds 0, hp.eventually_ge_atTop t₀, hphase] with n hn hp hphase
  have := P572.HelperLiftProbability_of c buffers s interval hbuffers hs hf n
  apply retained_at c (s n) (interval n) (K n) h (η n) tolerance base slope C c₀ (α n)
    (S20.liftedLaw c (helperExperiment c buffers s interval) n) (hw.1.1 n)
    (lifted_candidates c buffers s interval n) hphase
  intro m F replace X hF
  have hlast : t₀ ≤ (S20.shellScales c (s n)).r (S20.shellScales c (s n)).J :=
    hp.trans (hn _ (Nat.le_add_right _ 0)).1
  simpa [S20.shellScales] using hgrid m F replace X (S20.shellScales c (s n)) rfl hlast hF

end CriticalFK.P586
