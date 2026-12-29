import CriticalFK.P471SequenceLaw
import CriticalFK.S44Bridge

/-! The probability and parent marginal require no open geometric input.
The three almost-every-label inputs assemble into the full marked law. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P471
open S07

theorem J_probability {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    IsProbabilityMeasure (S05.J 2 z) := by
  have := K_probability (show 0 < z.1 + z.2 from add_pos hz.1 hz.2)
  exact (Measure.isProbabilityMeasure_map_iff
    (P91.measurable_mark (z.1 / S05.total z)).aemeasurable).mpr this

theorem cutLaw_probability {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    IsProbabilityMeasure (S44.cutLaw z) := by
  have := J_probability hz
  have := S44.critLaw_prob
  change IsProbabilityMeasure ((S05.J 2 z).prod S44.critLaw)
  infer_instance

theorem cutLaw_parent (z : ℝ × ℝ) :
    (S44.cutLaw z).map (fun p => ((cutReadout 2 p).parent.disk,
      (cutReadout 2 p).parent.target)) = S05.J 2 z := by
  have := S44.critLaw_prob
  change ((S05.J 2 z).prod S44.critLaw).map Prod.fst = _
  simp only [Measure.map_fst_prod, measure_univ, one_smul]

/-- The full law before removing the exceptional target labels. -/
theorem almost_marked_law (hpath : S44.Q15_path) (hmarked : S44.Q15_marked)
    (hpast : S44.Q14_times) :
    S44.ForSplits fun z => CriticalMarkedCuttingLaw (S44.cutLaw z) (cutReadout 2) z := by
  intro s hs
  filter_upwards [hpath s hs, hmarked s hs, hpast s hs,
    ae_restrict_mem measurableSet_Ioo] with u hpath hmarked hpast hu
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.mpr hu.2)⟩
  exact ⟨cutLaw_probability hz, hpath.1, cutLaw_parent _, hmarked, hpast⟩

#print axioms almost_marked_law

end CriticalFK.P471
