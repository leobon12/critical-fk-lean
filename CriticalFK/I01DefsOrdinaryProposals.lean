import CriticalFK.I01DefsOrdinaryFields
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Private shifted-field proposals for Section 9. There is one countable
pool, indexed before observing success. Its conditional laws are fixed by
the joint ordinary experiment, not by shortcut or modification estimates. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.I01

def OrdinaryGivenFieldsSpec {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω)
    (K : Kernel (PlaneField × S10.AuxiliaryField) (OrdinaryFieldSample Ω)) : Prop :=
  IsMarkovKernel K ∧
  (ordinaryFieldLaw x).map (fun ω => (ordinaryFields x ω,ω)) =
    ((ordinaryFieldLaw x).map (ordinaryFields x)).compProd K

def ordinaryGivenFields {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) :
    Kernel (PlaneField × S10.AuxiliaryField) (OrdinaryFieldSample Ω) :=
  if h : ∃ K, OrdinaryGivenFieldsSpec x K then h.choose else 0

/-- A geometric grid address, a compartment code, and a rational height.
Every proposal uses a private coordinate even when its height is repeated. -/
abbrev OrdinaryProposalKey := S15.GridCode × ℕ × ℚ

abbrev OrdinaryProposalSample (Ω : Type) :=
  OrdinaryFieldSample Ω × (OrdinaryProposalKey → OrdinaryFieldSample Ω)

def shiftedOrdinaryFields {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ω : OrdinaryFieldSample Ω) (b : ℝ) :
    PlaneField × S10.AuxiliaryField := (shift (x.field ω.1) b,ω.2.1)

def ordinaryProposalLaw {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) : Measure (OrdinaryProposalSample Ω) :=
  (ordinaryFieldLaw x).bind (fun ω =>
    (Measure.infinitePi (fun key : OrdinaryProposalKey =>
      ordinaryGivenFields x (shiftedOrdinaryFields x ω key.2.2))).map
      (fun pool => (ω,pool)))

def ordinaryProposalExtension {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) : OrdinaryData (OrdinaryProposalSample Ω) where
  law := ordinaryProposalLaw x
  index := x.index
  unit := x.unit
  finite i j ω := x.finite i j ω.1.1
  limit ω := x.limit ω.1.1
  height ω := x.height ω.1.1

def proposedOrdinary {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (key : OrdinaryProposalKey) :
    OrdinaryData (OrdinaryProposalSample Ω) where
  law := ordinaryProposalLaw x
  index := x.index
  unit := x.unit
  finite i j ω := x.finite i j (ω.2 key).1
  limit ω := x.limit (ω.2 key).1
  height ω := x.height (ω.2 key).1

/-- The proposed metric is computed from the requested field, not from an
unverified equality between a sampled field and the requested one. -/
def proposedMetric {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (key : OrdinaryProposalKey)
    (ω : OrdinaryProposalSample Ω) : P02.Distance prototypeChart.1 :=
  S02.localMetric ξ D prototypeChart.1
    (restrictField prototypeChart.1 (shiftedOrdinaryFields x ω.1 key.2.2).1)

theorem proposedOrdinary_observations {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (key : OrdinaryProposalKey) (ξ : ℝ) (i : ℤ)
    (ω : OrdinaryProposalSample Ω) :
    (proposedOrdinary x key).observations ξ i ω =
      x.observations ξ i (ω.2 key).1 := rfl

end CriticalFK.I01
