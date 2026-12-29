import CriticalFK.P1085FiniteWindows
import CriticalFK.P1085Extension
import CriticalFK.P1085GaussianDefs

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1085
open S10 P203 P801

/-- Upgrade P206.gaussian_sleeve_trace (P206SleeveVariance) to one
full-measure event for all tests and rotations on a fixed chart. Use its
uniform sleeve_cov_le estimate to bound a negative Sobolev norm by a
summable sequence, then smooth-test duality. Countable mode convergence
alone is insufficient. -/
def Gap1 : Prop := GaussianSleeveRegularity

/-- Assuming the fixed-chart regularity interface, retain one real lift
on both sides of each finite-disk wall. Use actual signed nodes and their
conditional laws from P203SignedConditional, the rerooted exterior law,
and height alignment in P38BoundaryAlignment. Apply regularity only after
fixing a conditional chart; justify the common full-measure event on the
original sample space. -/
def Gap2 : Prop := GaussianSleeveRegularity →
  S43.U6_1a → S43.WholePlaneMobius →
  S10.U6_1c_disk → S10.U6_1c_removal → JointLocality →
  BoundaryComparison → CrosscutExclusion → RerootingTopology → DiskStabilization →
  ∀ (p : Bool) (n R : ℕ), n ≤ R →
    ∀ᵐ x ∂mixedDiskSamples p R,
      LocalTraceSystem n (reduceField commonPeriod (restrictField (fieldBall n) x.1)) x.2

theorem Gap3_plan (h1 : Gap1) (h2 : Gap2) : CriticalFK.P1024.Gap3 := by
  intro hF hM hD hR hj hb hx ht hs p Q hg hl _hc
  apply exists_lifts_of_local Q hg _ localLiftAtWall_extend
  intro n
  apply localTraceSystem_limit_unmeasurable hF hg hl n
  filter_upwards [eventually_ge_atTop n] with R hRn
  exact h2 h1 hF hM hD hR hj hb hx ht hs p n R hRn

end CriticalFK.P1085
