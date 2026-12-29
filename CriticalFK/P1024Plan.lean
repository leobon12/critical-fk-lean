import CriticalFK.P801Plan
import CriticalFK.P1024MomentLimit

/-! Four separate obligations for the whole-loop Palm passage. None changes
the source target, and none assumes any of the other P801 gaps as a theorem. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1024
open S10 P801

/-- Count loops separating two rational closed balls inside a fixed ball.
Use P38.pointRest_probability (P38PointKernel) and the conformal radius law
P38.root_smallPointCell_probability_conformal (P38RadiusLaw) for renewal bounds,
and P203.wallCounting_signedDiskSystem (P203SignedCounting) to identify
the count. The windows cover valid pole-free walls. The local-limit passage
and marginal exhaustion are already proved by countingControl_of_windows
in P1024MomentLimit.lean. -/
def Gap1 : Prop := S43.U6_1a → ∀ p : Bool, DiskCountingWindows p

/-- Reroot on a countable partition determined by the counted loop shape.
Retain both fresh side records, using P203.fibre_signedSamples_product
(P203SignedConditional.lean),
the full-record locality and rooted comparison hypotheses. Finite-window
uniform integrability from CountingControl permits passage of the joint
character to the local limit; the simultaneous lift is supplied as a premise. -/
def Gap2 : Prop := S43.U6_1a → S43.WholePlaneMobius →
  S10.U6_1c_disk → S10.U6_1c_removal →
  JointLocality → BoundaryComparison → CrosscutExclusion →
  RerootingTopology → DiskStabilization →
  ∀ (p : Bool) (Q : Measure WallSample),
    P203.SphereGeometry p Q → P203.LocalDiskLimit p Q →
    P203.CountingControl p Q →
    (∀ᵐ x ∂wallCampbell Q, LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2)) →
    SideGaussian (wallCampbell Q)

/-- Use finite loop windows and the local joint field law to identify a
single real lift with both side traces. Upgrade countably many sleeve tests
to AngularTrace by distributional regularity, including all chart rotations.
P38.BoundaryHeight.unique in P38BoundaryAlignment supplies height uniqueness, not this simultaneous
angular trace statement. -/
def Gap3 : Prop := S43.U6_1a → S43.WholePlaneMobius →
  S10.U6_1c_disk → S10.U6_1c_removal → JointLocality →
  BoundaryComparison → CrosscutExclusion → RerootingTopology → DiskStabilization →
  ∀ (p : Bool) (Q : Measure WallSample),
    P203.SphereGeometry p Q → P203.LocalDiskLimit p Q →
    P203.CountingControl p Q →
    ∀ᵐ x ∂wallCampbell Q, ∃ h, LiftAtWall x.1.1 x.2 h

/-- On finite whole-loop windows, use uniqueness of the full two-valued
coupling (P203SignedLocalCoupling) to identify actual direct children on each side. Countably
exhaust descendants and remove carpet-supported differences using the
named disk/removal statements. Retain the common lift supplied as a premise;
no arc marking is used. -/
def Gap4 : Prop := S43.U6_1a → S43.WholePlaneMobius →
  S10.U6_1c_disk → S10.U6_1c_removal → JointLocality →
  BoundaryComparison → CrosscutExclusion → RerootingTopology → DiskStabilization →
  ∀ (p : Bool) (Q : Measure WallSample),
    P203.SphereGeometry p Q → P203.LocalDiskLimit p Q →
    P203.CountingControl p Q → SideGaussian (wallCampbell Q) →
    (∀ᵐ x ∂wallCampbell Q, LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2)) →
    ∀ᵐ x ∂wallCampbell Q, ∀ s,
      pt '' (sideLayer x s).trace = sideCarpet x.1.2 x.2 s \ {pole}

theorem Gap9_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) :
    CriticalFK.P801.Gap9 := by
  intro hF hM hD hR hj hb hx ht hs p Q hg hl
  have hc := countingControl_of_windows hF hg hl (h1 hF p)
  have hli : ∀ᵐ x ∂wallCampbell Q, LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2) := by
    filter_upwards [h3 hF hM hD hR hj hb hx ht hs p Q hg hl hc] with x hx
    exact Classical.epsilon_spec hx
  have hga := h2 hF hM hD hR hj hb hx ht hs p Q hg hl hc hli
  exact ⟨hli, hga, h4 hF hM hD hR hj hb hx ht hs p Q hg hl hc hga hli, hc.1⟩

end CriticalFK.P1024
