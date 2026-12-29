import CriticalFK.P65SamplingIntegrals

/-! DMS Proposition A.13 for the unit-area ordinary sphere. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P65
open ST2

/-- The two old ends and one fresh area sample give the same normalized state
law as three fresh area samples. Only the named rerooting and setup statements
are hypotheses; the coordinate and inversion facts are proved library results. -/
theorem EndsAreSamples_of (hR : CriticalFK.S33.Reroot)
    (hS : CriticalFK.ST2.SubcriticalSetupAll) : CriticalFK.S33.EndsAreSamples := by
  intro γ hγ
  obtain ⟨hm, hp, hd, hs⟩ := end_sampling_clauses_of hS γ hγ
  refine ⟨hm, hp, hd, hs, ?_⟩
  apply Measure.ext_of_lintegral
  intro Φ hΦ
  rw [end_lintegral_plain (hS γ hγ) hΦ, samples_lintegral_plain (hS γ hγ) hΦ]
  exact unit_ends_to_samples hR hγ hΦ

end CriticalFK.P65
