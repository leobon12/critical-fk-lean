import CriticalFK.P801Assembly
import CriticalFK.P801Witness
import CriticalFK.P801PairWitness
import CriticalFK.P802
import CriticalFK.P803

/-! They refine H13's twelve lemmas. None assumes the old arc-resampling route. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P801
open S10

/-- H13.1: multiply exterior-measurable avoidance KERNELS, retain the
success flag, and exhaust the random intersection. Preserve full tests and
both records in the union theorem; the failure branch reveals the field.
Use P25Side.LSet, P25Union, P201Core.fill and P38CellTransfer. The disk
Markov input is InteriorMarkov, never independence of realized records. -/
def Gap1 : Prop := S43.U6_1a → JointLocality

/-- H13.2, now proved by P802.Extremal_of: localized extremal containment with
bounded mollifications of the FULL mean through A, and arbitrary fat B.
This is exactly the shared X6 interface, without a second formulation. -/
def Gap2 : Prop := CriticalFK.X6.Extremal

/-- H13.3 plus STAR: localize geometry in prime-end charts; Gaussian
boundary estimates, a countable net and harmonic estimates identify the
open-arc trace. Extremal containment gives STAR and equal-domain rigidity.
STAR requires a real height gap of at least 2 * heightGap. Use
P38BoundaryAlignment, P25Mean and the full intersection records of
Gap1. Boundary sleeves force infinitely many children of BOTH signs;
no independent sibling signs are assumed. -/
def Gap3 : Prop := S43.U6_1a → JointLocality → X6.Extremal → BoundaryComparison

/-- H13.4's combinatorial core, proved by P803.Coalesce_of. Each original
walk has fair independent increments; the two walks need not be independent.
Use deterministic integer offsets and finite unions over deterministic walk
blocks, never a fair-walk claim after an anticipative restart. Scale tightness is assigned separately to Gap7. -/
def Gap4 : Prop := CriticalFK.X6.Coalesce

/-- H13.5: condition on the complete intersection record, harmonic shift
and prime-end chart; couple the ordinary step-boundary SLE4 there. The local
set is the COMPLEMENT of its open side. Use Gap2 at countably many points
and P38NestedContainment; endpoint impressions contradict compact child
containment, including one physical contact. -/
def Gap5 : Prop := S43.U6_1a → JointLocality → X6.Extremal →
  BoundaryComparison → CrosscutExclusion

/-- H13.6: deterministic rooted rerooting. Treat tangencies and the
sphere-union exception in LOC'; compare parent indices in ONE lift.
An open ball, not merely a path, meets a child; both surviving child signs
fix the parent height. Use P38BoundarySeparation.SeparatedDomainTree and
Jordan separation. Only sides avoiding the respective roots are assumed
Gibbs here; both roots have RootExhaustion. -/
def Gap6 : Prop := RerootingTopology

/-- First half of H13.7: period-4 field coupling with a retained Markov
flag; stop each chain in its OWN hierarchy. Prove tight entry depths and
finite-depth inradius tails before applying X6.Coalesce. Use
P203FieldCoupling.eventually_signed_field_coupling, P38PointKernel,
P38RadiusTail and P203SignedLocalCoupling.signedLocal_tv_le. Exact signed
joint marginals give JointDiskCauchy. -/
def Gap7 : Prop := S43.U6_1a → JointLocality → BoundaryComparison →
  X6.Coalesce → DiskStabilization

/-- Second half of H13.7: complete/glue the joint local laws in total
variation; enumerate signed counts measurably. A surrounding common cell
controls unmatched loops in spherical matching topology. Use
P203FieldGluing.glue_local_fields, P203WallSequence/P203WallMeasurable,
P38CommonCellCoupling and P38RoundDisks. Retain exact all-real-radius
canonical couplings as well as both signed limits. -/
def Gap8 : Prop := S43.U6_1a → DiskStabilization → LimitConstruction

/-- H13.8: count on loop-shape windows separating rational balls; renewal
estimates give finite expected counts and the loop-marginal exhaustion.
Reroot on a countable shape-measurable partition, retain BOTH fresh side
records, and pass joint characters/lifts/carpets to the local limit.
Use P203Campbell, P203SignedConditional, P38 conformal-radius bounds and
P38BoundaryAlignment. -/
def Gap9 : Prop := S43.U6_1a → S43.WholePlaneMobius →
  S10.U6_1c_disk → S10.U6_1c_removal → JointLocality →
  BoundaryComparison → CrosscutExclusion → RerootingTopology → DiskStabilization →
  ∀ (p : Bool) (Q : Measure WallSample),
    P203.SphereGeometry p Q → P203.LocalDiskLimit p Q → PalmData Q

/-- First half of H13.9, for EVERY preliminary witness: recover full
canonical side trees and finite earlier-record characters from the two-side
Palm prescription. Reindex geometrically, not by arbitrary list slots.
Use P201 full coupling uniqueness, P203Generations.generationLayer_reveals,
P203SignedConditional and P200Removal/P204OffWall. Tests crossing carpets
are essential. -/
def Gap10 : Prop := S43.U6_1a → S10.U6_1c_disk → S10.U6_1c_removal →
  BoundaryComparison → UniversalGibbs

/-- Second half of H13.9: full finite-layer means have residual variance
tending to zero; recover a countable separating set of distribution tests.
Use P203GenerationVariance, P203GenerationRecovery, P203SignedRecovery and
P203FieldGluing. Glue with ONE period-4 shift on overlaps. Removal handles
tests meeting carpets. Output local measurable readouts for arbitrary
enumerations; P203Reconstruction assembles them. -/
def Gap11 : Prop := S43.U6_1a → S10.U6_1c_disk → S10.U6_1c_removal →
  ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling p Q →
    FullSphereGibbs Q → LocalRecovery Q

/-- H13.10's probabilistic part: on the ACTUAL product of two arbitrary
preliminary disintegrations, prove admissibility of retained finite records.
Apply uniform stopping-scale/coalescence estimates, then send the failure
bound to zero on countably many balls. Use P38AllRadii dilation covariance,
P38PointKernel, Gap7's scale estimates and P203Kernels. -/
def Gap12 : Prop := S43.U6_1a → S43.WholePlane → JointLocality →
  BoundaryComparison → X6.Coalesce → CrosscutExclusion → DiskStabilization →
  ConditionalCoalescence

/-- Deterministic part of H13.11: inner and outer children accumulate
on a compact arc. Prove the finite-parent lemma using nesting AND boundary
diameters, then disjointness and connectedness identify one parent loop.
Exhaust the arc and use aligned traces for level and left-side data.
Use P38BoundarySeparation and S10.LocalPortion; all curves are handled on
one sample, without uncountable null intersections. -/
def Gap13 : Prop := ArcPropagation

/-- H13.12's deterministic part: opposite parity and the four side means
exclude crossing by the proper-component lemma. Treat single-point/Cantor
contacts and shared boundary pieces; STAR plus compact containment forces
the real wall level to equal the touched side mean. Use Jordan separation,
ProperBoundaryComponent and the supplied CellComparison. Both orders are
included. -/
def Gap14 : Prop := ContactTopology

/-- Remaining stochastic assembly of H13.11–12: on finite whole-loop
Palm windows, Bayes plus full-field removal preserves a loop under the
exact exterior kernel. Determination transfers it to the selected walls.
Prove LOC' and the aligned-lift comparison certificates on this pair law;
for opposite parities identify actualLevel after changing the common lift.
Use P203Kernels, P208Sampling, P204OffWall; 450–600 lines, no arc resampling. -/
def Gap15 : Prop := S43.U6_1a → S10.U6_1b → S10.U6_1h →
  S10.U6_1c_removal → JointLocality → BoundaryComparison → CrosscutExclusion →
  UniversalGibbs → PairRealization

/-- Probabilistic transport assembly for inversion (split from H13.6–7).
Transport the FIELD and its rooted forest by an affine map or inversion,
using scalar field covariance. Couple retained records and apply marginal
coalescence to give small common cells. Only root-avoiding sides are Gibbs;
Retain enclosing cells giving RootExhaustion at BOTH transported roots.
Gap6 then identifies the systems. Use P38FieldReadoutAssembly,
P38CollectionAction and Gap7's bounds. -/
def Gap16 : Prop := S43.U6_1a → JointLocality → BoundaryComparison →
  X6.Coalesce → CrosscutExclusion → DiskStabilization → LimitConstruction →
  GeneratorTransport

/-- The two shared analytic/combinatorial obligations are already closed. -/
theorem Gap2_proved : Gap2 := P802.Extremal_of

theorem Gap4_proved : Gap4 := P803.Coalesce_of

/-- Exact whole-plane law and its geometric clauses. -/
theorem WholePlane_plan (hF : S43.U6_1a)
    (h1 : Gap1) (h3 : Gap3) (h7 : Gap7) (h8 : Gap8) :
    S43.WholePlane := by
  have h2 : Gap2 := P802.Extremal_of
  have h4 : Gap4 := P803.Coalesce_of
  have hj := h1 hF
  have hb := h3 hF hj h2
  exact wholePlane_of_limit hF (h8 hF (h7 hF hj hb h4))

/-- Exact all-radius, all-admissible-disk-law multiplicity coupling. -/
theorem WholePlaneLocalCoupling_plan (hF : S43.U6_1a)
    (h1 : Gap1) (h3 : Gap3) (h7 : Gap7) (h8 : Gap8) :
    S43.WholePlaneLocalCoupling := by
  have h2 : Gap2 := P802.Extremal_of
  have h4 : Gap4 := P803.Coalesce_of
  have hj := h1 hF
  have hb := h3 hF hj h2
  exact localCoupling_of_limit hF (h8 hF (h7 hF hj hb h4))

/-- Scalar field transport, rooted topology, and the proved Mobius generators. -/
theorem WholePlaneMobius_plan (hF : S43.U6_1a)
    (h1 : Gap1) (h3 : Gap3) (h5 : Gap5)
    (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) (h16 : Gap16) :
    S43.WholePlaneMobius := by
  have h2 : Gap2 := P802.Extremal_of
  have h4 : Gap4 := P803.Coalesce_of
  have hj := h1 hF
  have hb := h3 hF hj h2
  have hn := h5 hF hj h2 hb
  have hd := h7 hF hj hb h4
  exact mobius_of_transport h6 (h16 hF hj hb h4 hn hd (h8 hF hd))

/-- Determination of the selected physical configuration, with exact kernels. -/
theorem U6_1h_plan (hF : S43.U6_1a) (hW : S43.WholePlane) (hB : S10.U6_1b)
    (hD : S10.U6_1c_disk) (hR : S10.U6_1c_removal)
    (h1 : Gap1) (h3 : Gap3) (h5 : Gap5)
    (h6 : Gap6) (h7 : Gap7) (h10 : Gap10) (h12 : Gap12) : S10.U6_1h := by
  have h2 : Gap2 := P802.Extremal_of
  have h4 : Gap4 := P803.Coalesce_of
  have hj := h1 hF
  have hb := h3 hF hj h2
  exact determination_of_certificates hB (h10 hF hD hR hb)
    (h12 hF hW hj hb h4 (h5 hF hj h2 hb) (h7 hF hj hb h4)) h6

/-- Pull the exterior-kernel certificate back to every CountableExtensions law. -/
theorem P6_1_local_plan (hF : S43.U6_1a) (hB : S10.U6_1b) (hH : S10.U6_1h)
    (hD : S10.U6_1c_disk) (hR : S10.U6_1c_removal)
    (h1 : Gap1) (h3 : Gap3) (h5 : Gap5) (h10 : Gap10)
    (h13 : Gap13) (h15 : Gap15) : S10.P6_1_local := by
  have h2 : Gap2 := P802.Extremal_of
  have hj := h1 hF
  have hb := h3 hF hj h2
  exact local_of_realization hH
    (h15 hF hB hH hR hj hb (h5 hF hj h2 hb) (h10 hF hD hR hb)) h13

/-- Both contact orders and the actual wall-normalized real lift. -/
theorem P6_1_geometry_plan (hF : S43.U6_1a) (hB : S10.U6_1b) (hH : S10.U6_1h)
    (hD : S10.U6_1c_disk) (hR : S10.U6_1c_removal)
    (h1 : Gap1) (h3 : Gap3) (h5 : Gap5) (h10 : Gap10)
    (h14 : Gap14) (h15 : Gap15) : S10.P6_1_geometry := by
  have h2 : Gap2 := P802.Extremal_of
  have hj := h1 hF
  have hb := h3 hF hj h2
  exact geometry_of_realization hH
    (h15 hF hB hH hR hj hb (h5 hF hj h2 hb) (h10 hF hD hR hb)) h14

theorem preliminary43_exists_plan (hF : S43.U6_1a) (hM : S43.WholePlaneMobius)
    (hD : S10.U6_1c_disk) (hR : S10.U6_1c_removal)
    (h1 : Gap1) (h3 : Gap3) (h5 : Gap5)
    (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) (h9 : Gap9) :
    ∀ p : Bool, ∃ Q : Measure WallSample, P203.PreliminaryCoupling43 p Q := by
  have h2 : Gap2 := P802.Extremal_of
  have h4 : Gap4 := P803.Coalesce_of
  have hj := h1 hF
  have hb := h3 hF hj h2
  have hn := h5 hF hj h2 hb
  have hd := h7 hF hj hb h4
  obtain ⟨ν, hν, hc, hQ⟩ := h8 hF hd
  intro p
  obtain ⟨Q, hg, hl, hm⟩ := hQ p
  exact ⟨Q, preliminary43_of_palm hg (h9 hF hM hD hR hj hb hn h6 hd p Q hg hl)⟩

/-- FairExists is the
named selector step P644, not a new Section 6 hypothesis or a gap. -/
theorem U6_1b_plan (hF : S43.U6_1a) (hM : S43.WholePlaneMobius)
    (hD : S10.U6_1c_disk) (hR : S10.U6_1c_removal) (hFair : S10.FairExists)
    (h1 : Gap1) (h3 : Gap3) (h5 : Gap5)
    (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) (h9 : Gap9) (h10 : Gap10) (h11 : Gap11) :
    S10.U6_1b := by
  have h2 : Gap2 := P802.Extremal_of
  have h4 : Gap4 := P803.Coalesce_of
  have hex : ∀ p : Bool, ∃ Q : Measure WallSample, PreliminaryCoupling p Q := by
    exact preliminary43_exists_plan hF hM hD hR h1 h3 h5 h6 h7 h8 h9
  have hs : ∀ p, PreliminaryCoupling p (preliminaryLaw p) := fun p =>
    (Classical.epsilon_spec (hFair p (hex p))).1
  apply P203.assemble_from_selected_spec hs
  intro p Q hQ
  exact (P203.reconstruction_iff_local Q).2
    (h11 hF hD hR p Q hQ (h10 hF hD hR (h3 hF (h1 hF) h2) p Q hQ))

end CriticalFK.P801
