import CriticalFK.I01DefsOrdinaryProposals
import CriticalFK.ST3Topology
import IGBlueprint.Lib.N72_0FinVsb

/-! Standard Borel carriers for the actual conditional proposal experiment.
The field quotient and the unrooted loop keep their owners' sigma algebras. -/
noncomputable section
open MeasureTheory IGBlueprint
namespace CriticalFK.I01

instance ordinaryPlaneField_standard : StandardBorelSpace PlaneField :=
  LQGMetric.standardBorelSpace_distOn ⊤

instance ordinaryAuxiliaryField_standard : StandardBorelSpace S10.AuxiliaryField :=
  IGBlueprint.Lib.N72_0Fin.Vis.std_mod S10.commonPeriod_pos

instance ordinaryLoop_standard : StandardBorelSpace ST3.Loop := by
  letI := ST3.loop_polish
  infer_instance

def wallCode (w : S10.Wall) : ST3.Loop × Sph × ℤ :=
  (w.loop,w.leftPoint,w.level)

def wallDecode (w : ST3.Loop × Sph × ℤ) : S10.Wall :=
  ⟨w.1,w.2.1,w.2.2⟩

instance ordinaryWall_standard : StandardBorelSpace S10.Wall := by
  apply IGBlueprint.Lib.N72_0Fin.Vis.std_of_code
    (c := wallCode) (d := wallDecode)
  · exact measurable_iff_comap_le.mpr le_rfl
  · apply measurable_comap_iff.mpr
    exact measurable_id
  · intro w
    rfl

instance ordinaryWallSample_standard : StandardBorelSpace S10.WallSample :=
  inferInstance

instance ordinaryFieldSample_standard {Ω : Type} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] : StandardBorelSpace (OrdinaryFieldSample Ω) :=
  inferInstance

instance ordinaryProposalSample_standard {Ω : Type} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] : StandardBorelSpace (OrdinaryProposalSample Ω) :=
  inferInstance

#print axioms ordinaryWall_standard
#print axioms ordinaryAuxiliaryField_standard

end CriticalFK.I01
