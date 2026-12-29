import CriticalFK.P1018Defs

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1018
open S10 P801

/-- Prove chartTransport measurable and its field marginal equal to chartLaw,
then disintegrate the two joint laws. Use P38.wpField_scalar_inversion,
wpField_scalar_scale/translation (P38Inversion), P204.measurable_wallImage
(P204WallCoordinates), P203.measurable_unmarked (P203WallMeasurable),
and P206.ae_conditional_product_left/right (P206Product). Preserve
ValidSystem under the homeomorphism. -/
def Gap1 : Prop :=
  ∀ Q : ProbabilityMeasure WallSample,
    P203.SphereGeometry false (Q : Measure WallSample) →
    ∀ g : Generator, Marginals Q g

/-- Transfer full rooted disk hierarchies, null carpets and both child
signs through the signed joint local limit. Transport their side traces
through the punctured chart, retaining a lift of its observed field.
Use P801.ae_diskHierarchy_realized (P801Witness), P203.LocalDiskLimit
(P203PlanData), P38.s43_nestedDisk_conformal (P38ConformalReadout),
and P206.ae_conditional_product_left/right (P206Product). Only
root-avoiding sides are requested. Also retain enclosing cells giving
RootExhaustion at pole and g.homeo pole. -/
def Gap2 : Prop := S43.U6_1a → JointLocality → BoundaryComparison →
  DiskStabilization → ∀ Q : ProbabilityMeasure WallSample,
    P203.SphereGeometry false (Q : Measure WallSample) →
    P203.LocalDiskLimit false (Q : Measure WallSample) →
    ∀ g : Generator, RootedLifts Q g

/-- Retain the finite earlier/exterior records on the actual conditional
product, establish the localized InteriorMarkov identities, and pass
STAR, crosscut exclusion and height rigidity to the rooted side trees.
Use P801.JointLocality/BoundaryComparison (P801LocalDefs),
P38.boundaryHeight_eq_of_field_shift (P38BoundaryAlignment), and
P208.sampled_conditional_pair_law (P208Sampling). The same integer shift
must work for every wall pair. -/
def Gap3 : Prop := S43.U6_1a → JointLocality → BoundaryComparison →
  CrosscutExclusion → DiskStabilization →
  ∀ Q : ProbabilityMeasure WallSample,
    P203.SphereGeometry false (Q : Measure WallSample) →
    P203.LocalDiskLimit false (Q : Measure WallSample) →
    ∀ g : Generator, Comparisons Q g

/-- On the same fixed product, localize away from both roots, control
entry depths and inradii, and apply marginal-walk coalescence. Send the
failure bound to zero on a countable family of balls. Use
P801.StableDiskCouplings (P801LimitDefs), P38.pointRest_probability
(P38PointKernel), P38.coupling_radius_ratio_tail (P38RadiusTail), and
X6.Coalesce (X6Statements). No joint independence of the two marginal
walks may be assumed. -/
def Gap4 : Prop := S43.U6_1a → JointLocality → BoundaryComparison →
  X6.Coalesce → CrosscutExclusion → DiskStabilization →
  ∀ Q : ProbabilityMeasure WallSample,
    P203.SphereGeometry false (Q : Measure WallSample) →
    P203.LocalDiskLimit false (Q : Measure WallSample) →
    ∀ g : Generator, ∀ᵐ x ∂pairLaw Q g, SmallCommonCells univ x.2.1 x.2.2

/-- NEW. Only for the inversion: STAR for a cell of the first system around `0` and a cell of
the second one around the pole. Between their boundaries the field is conditioned on both records and has
two constant boundary values; compare the next layer of each system in this annulus. For affine maps the
statement is empty (`separators_affine`). `P1120.separator_self`: true when the systems coincide. -/
def Gap5 : Prop := S43.U6_1a → JointLocality → BoundaryComparison →
  CrosscutExclusion → DiskStabilization →
  ∀ Q : ProbabilityMeasure WallSample,
    P203.SphereGeometry false (Q : Measure WallSample) →
    P203.LocalDiskLimit false (Q : Measure WallSample) →
    Separators Q .inversion

theorem Gap16_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) :
    P801.Gap16 := by
  intro hF hj hb hco hn hd hl
  obtain ⟨ν, hν, _, hQ⟩ := hl
  obtain ⟨Q, hg, hl, hmap⟩ := hQ false
  let Q' : ProbabilityMeasure WallSample := ⟨Q, hg.probability⟩
  have ht (g : Generator) (hA : Separators Q' g) : TransportPair ν g.homeo :=
    transportPair_of_certificates (Q := Q') hmap (h1 Q' hg g)
      (h2 hF hj hb hd Q' hg hl g) (h3 hF hj hb hn hd Q' hg hl g) hA
      (h4 hF hj hb hco hn hd Q' hg hl g)
  exact ⟨ν, hν.1, fun a b ha => ht (.affine a b ha) (separators_affine Q' a b ha),
    ht .inversion (h5 hF hj hb hn hd Q' hg hl)⟩

end CriticalFK.P1018
