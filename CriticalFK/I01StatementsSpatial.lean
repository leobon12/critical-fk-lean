import CriticalFK.I01DefsCommon

/-! Closed spatial targets on the sampled maps. The hypotheses describe the
common coupling; the coordinate conclusions are not among those hypotheses. -/
noncomputable section
open MeasureTheory Filter Set Topology
namespace CriticalFK.I01

/-- Common spatial realization, pp.91--97,124--128,148--150.
from: SpatialArrayExtractionExists,ExactConformalInput.
The former supplies the joint Section 5--7 objects; the latter is proved from
closed Section 8 density/germ statements on the EARLY extraction. This avoids
using a common extraction to justify the existence of that same extraction.
The neutral embedding of the companions comes from SpatialArrayExtractionExists: the area
marks of the finite maps are chosen LAST, after the embedded part.
The original size sequence need not be monotone; selected edge counts increase. -/
def CommonExtractionExists : Prop :=
  ∀ T : ℕ → ℝ, (∀ k, 0 < T k) →
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (x : SpatialData Ω) (s : ℕ → ℕ),
      StrictMono s ∧ x.index = n ∘ s ∧ IsCommonExtractionAt x T

/-- U8.5d, pp.149--150, actual maps. from: CommonExtractionExists,
S16.U8_5d. The entire sequence and its inverses use the same three marks. -/
def U8_5d : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω),
    IsCommonExtraction x → ∀ᵐ ω ∂x.law,
      TendstoUniformly (fun j => x.coordinate ω j)
        (S16.prescribedNormalization (x.marks ω)) atTop ∧
      TendstoUniformly (fun j => (x.coordinate ω j).symm)
        (S16.prescribedNormalization (x.marks ω)).symm atTop

/-- U8.5e, p.150. from: S16.U8_5e. This deterministic transfer statement
stays general; it contains no owner-supplied random experiment. -/
def U8_5e : Prop := S16.U8_5e

/-- P8.5, pp.148--150. from: U8_5d,U8_5e. Applied to the exact finite
uniformizations, and retaining the weighted and decorated transfer clauses. -/
def P8_5 : Prop :=
  (∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω),
    IsCommonExtraction x → x.CoordinateLimit) ∧
  S16.WeightedJointTransfer ∧ S16.SurfaceDecorationTransfer

/-- Loop-carrier inverse repair, pp.150,180,211. from:
S22.FiniteCarrierCompatibility and the two quotient constructions. Inverse
conversion is required on every locally finite collection, with multiplicity. -/
def LoopCarrierInverse : Prop :=
  Measurable oldLoops ∧
  (∀ Γ : ST3.LoopCollection, ∀ l : ST1.NonconstantLoop,
    (oldLoops Γ).multiplicity l = oldMultiplicity Γ l) ∧
  (∀ Γ Λ : ST3.LoopCollection, oldLoops Γ = oldLoops Λ → Γ = Λ)

/-- Identified companions on the SAME coupling, pp.150,180. from: P8_5,
LoopCarrierInverse,T1_1,marked conformal invariance. The law includes the
field/area dependence and independent CLE, after the common normalization. -/
def CompanionIdentification : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω),
    IsCommonExtraction x → ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric),
    ST2.IsCriticalDG ξ D → ∀ c : ℝ,
      (jointExtraction x D c).HasMarginals x.law ∧
      (jointExtraction x D c).Companions x.law

end CriticalFK.I01
