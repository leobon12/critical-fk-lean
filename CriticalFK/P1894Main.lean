import CriticalFK.P1894Nice
import CriticalFK.P1894Recipe
import CriticalFK.P1895
import CriticalFK.P231CallersOf

/-! P1894: the text of `P1868.Gap2` (without the plan file): the pool of the directions, from the named earlier steps. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1894
open I01 P1602 P1759 P1761 P1758
open S10 (Occurs walls ValidSystem AuxiliaryField auxiliaryLaw SameSystem)

/-- The text of `P1868.Gap2`. -/
theorem pools (h1 : CriticalFK.S43.U6_1a_signs) (h2 : CriticalFK.S02.CLE4SphereLaw) (h3 : CriticalFK.S10.U6_1c_disk) (h4 : CriticalFK.S10.U6_1c_removal)
    (h5 : CriticalFK.S10.P6_1) (m1 : CriticalFK.S44.Q13_chart) (m2 : CriticalFK.S44.Q13_fresh) (m3 : CriticalFK.S44.Q13_transport)
    (m4 : CriticalFK.S44.CritMap_exists) (m5 : CriticalFK.S44.Q13_trunk) (m6 : CriticalFK.S44.Q13_loops) (m7 : CriticalFK.S44.Q13_dense) :
    P1868.ForLaws fun Λ => FairDirections (Λ.map K13.frameOf) → DirectionPoolExists (Λ.map K13.frameOf) := by
  have H : WallInputs := ⟨P201.U6_1a_new, h1, h2, h3, h4, h5⟩
  intro Ω _ x hx q hq _ hf
  have := hq.markov
  have hk := P513.FieldCompanionExtension_of h2 h5.1
  have : IsMarkovKernel fieldCompanionKernel := hk.1
  have : IsProbabilityMeasure (fieldInputLaw .marks x) := by rw [painted_eq h2 h5.1 hx]; exact painted_prob h2 h5.1 hx
  have : IsProbabilityMeasure (K13.jointInput x q) := by unfold K13.jointInput; infer_instance
  have : IsProbabilityMeasure ((K13.jointInput x q).map K13.frameOf) := (Measure.isProbabilityMeasure_map_iff K13.frameOf_measurable.aemeasurable).2 inferInstance
  refine pool_exists (h5.2.1 false).1.1 hf ?_ fun U => ?_
  · refine ThickPoints.Ha.ae_map_of_ae K13.frameOf_measurable ?_
    filter_upwards [P1895.frames_good H (nice_ae H ⟨m1, m2, m3, m4, m5, m6, m7⟩) hx hq] with w ⟨a, b, c⟩
    refine ⟨a.valid, b.valid, fun W hW => ?_, fun W hW => ?_, b.parity, a.moved⟩
    · obtain ⟨V, hV, e⟩ := (c W.loop).1 ⟨W, hW, rfl⟩
      exact ⟨V, hV, congrArg ST3.Loop.trace e⟩
    · obtain ⟨V, hV, e⟩ := (c W.loop).2 ⟨W, hW, rfl⟩
      exact ⟨V, hV, (congrArg ST3.Loop.trace e).symm⟩
  · obtain ⟨G, g1, g2⟩ := P231.ae_same_walls h5.2.1 h5.2.2.1 U
    refine ⟨G, ThickPoints.Ha.ae_map_of_ae K13.frameOf_measurable ?_, fun J hJ J' hJ' e => g2 J hJ J' hJ' e false⟩
    filter_upwards [P1895.frames_good H g1 hx hq] with w hw using hw.1

end CriticalFK.P1894
