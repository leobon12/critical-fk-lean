import CriticalFK.P203PlanAssembly
import CriticalFK.P203MixedValidity
import CriticalFK.P203JointConsistency

/-! Seven independent remaining lemmas for U6.1b. Implication interfaces
let each lemma be proved independently of the other six. No new map step
is introduced. U6.1d and arc-content statements are not inputs.

The final two
lines selecting S10.preliminaryLaw must be installed after that switch;
the old soup predicate is intentionally not a gap of this plan. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10

/-- Iterate root sign resampling down finite generations, then pass to
cylinder events of the entire unsigned tree. Use `root_sign_resampling_joint`
(P203HierarchyCoordinates), `fibre_allDirectedSubtrees_product`
(P203AllSubtrees), and monotone-class uniqueness for countable products.
The root theorem already retains the field and every oriented descendant. -/
def Gap1 : Prop := S43.U6_1a → S43.U6_1a_signs → DiskSignFactorization

/-- Lift the unsigned local coupling to the ORIGINAL joint field/signed
law, using the supplied fair-sign factorization and the fair boundary phase.
First obtain a surrounding loop inside a FIXED finite buffer: transfer small
point-separating loops locally, then invert using WholePlaneMobius. Couple
unsigned loops in that buffer, match signs and phase on a common separator,
and recover the field by disk_field_from_directed_walls and conditional
subtree laws. -/
def Gap2 : Prop := S43.U6_1a → S43.NestedDisk → S43.WholePlane →
  S43.WholePlaneLocalCoupling → S43.WholePlaneMobius →
  DiskSignFactorization → JointDiskCauchy

/-- Complete the local laws in total variation; `jointLimit_probability`
and `jointLimits_consistent` (P203JointConsistency) then supply probability
and restriction consistency. Glue and enumerate signed counts using
P203WallSequence/P203WallMeasurable, with S43 for diameter finiteness and
pole avoidance. `localDiskLimit_field` (P203MixedDisk) already identifies
the global field marginal. Preserve the local JOINT laws. -/
def Gap3 : Prop := S43.U6_1a → S43.WholePlane → S43.WholePlaneMobius →
  JointDiskCauchy → ∀ p : Bool, ∃ Q : Measure WallSample,
    SphereGeometry p Q ∧ LocalDiskLimit p Q

/-- Use windows of loops separating two fixed rational closed balls,
with trace in a larger ball. Independent signed increments and the fourth
moment of a neutral smooth field average bound the square of the count,
uniformly in the outer radius. Transfer truncated moments by joint TV;
these windows cover every valid pole-free loop and give loop-marginal
sigma-finiteness. -/
def Gap4 : Prop := S43.U6_1a → DiskSignFactorization →
  ∀ (p : Bool) (Q : Measure WallSample),
    SphereGeometry p Q → LocalDiskLimit p Q → CountingControl p Q

/-- Prove the TWO-side counting-Palm characteristic identity for a local
limit. Use conditional fresh disk fillings (P203SignedConditional), the
supplied signed factorization, and Mobius transport to treat the exterior
side. Count only loop-measurable finite windows; CountingControl supplies
uniform integrability for the passage from finite disks. -/
def Gap5 : Prop := S43.U6_1a → S43.WholePlaneMobius → DiskSignFactorization →
  ∀ (p : Bool) (Q : Measure WallSample), SphereGeometry p Q →
    LocalDiskLimit p Q → CountingControl p Q → SideGaussian (wallCampbell Q)

/-- Transfer the common real lift and the two side-carpet identities.
Use the local joint laws, boundary-height/sleeve readers, and full coupling
uniqueness in U6_1a (not merely uniqueness of harmonic labels). Apply the
given SideGaussian law on finite counting windows and S10.U6_1c_disk to
remove exceptional carpet-supported differences. P201/P202 and the signed
restriction lemmas supply the disk identities. -/
def Gap6 : Prop := S43.U6_1a → S10.U6_1c_disk → S10.U6_1c_removal →
  ∀ (p : Bool) (Q : Measure WallSample), SphereGeometry p Q →
    LocalDiskLimit p Q → CountingControl p Q → SideGaussian (wallCampbell Q) →
    (∀ᵐ x ∂wallCampbell Q, LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2)) ∧
    (∀ᵐ x ∂wallCampbell Q, ∀ s,
      pt '' (sideLayer x s).trace = sideCarpet x.1.2 x.2 s \ {pole})

/-- Reconstruct for ANY qualifying law and ANY valid enumeration, not
only the particular limit law. Reindex side descendants geometrically,
apply disk_field_from_signed_walls in countably many side charts, and use
the carpet-removal clause for agreement on overlaps. The countable local
readouts glue by reconstruction_iff_local (P203Reconstruction); its Borel
factorization supplies a total map. -/
def Gap7 : Prop := S43.U6_1a → S43.WholePlane → S43.WholePlaneMobius →
  S10.U6_1c_disk → S10.U6_1c_removal →
  ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling43 p Q → Reconstructs Q

/-- Complete assembly of the S43 construction, with every remaining
mathematical obligation exposed. The statement-file alias migration is
not silently assumed or replaced by an old soup identification theorem. -/
theorem U6_1b43_plan
    (hF : S43.U6_1a) (hS : S43.U6_1a_signs) (hD : S43.NestedDisk)
    (hW : S43.WholePlane) (hL : S43.WholePlaneLocalCoupling)
    (hM : S43.WholePlaneMobius) (hC : S10.U6_1c_disk) (hR : S10.U6_1c_removal)
    (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5)
    (g6 : Gap6) (g7 : Gap7) : U6_1b43 := by
  have hs := g1 hF hS
  have ht := g2 hF hD hW hL hM hs
  constructor
  · intro p
    obtain ⟨Q, hQ, hlim⟩ := g3 hF hW hM ht p
    have hc := g4 hF hs p Q hQ hlim
    have hg := g5 hF hM hs p Q hQ hlim hc
    obtain ⟨hl, hp⟩ := g6 hF hC hR p Q hQ hlim hc hg
    exact ⟨Q, preliminary43_of_geometry hQ hl hg hp hc.1⟩
  · intro p Q hQ
    exact ⟨kernels43 hQ, g7 hF hW hM hC hR p Q hQ⟩

end CriticalFK.P203
