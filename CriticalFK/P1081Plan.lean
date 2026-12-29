import CriticalFK.P1081Outline
import CriticalFK.P1081Records
import CriticalFK.P1099

/-! Six independent analytic/geometric obligations. The exact P1014.Gap2
assembly below uses the original kernels in both orders. No result from
P1014.Gap1 or P1014.Gap3, or alternative favorable coupling, is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1081
open S10 P801

/-- Prove whole-loop locality for an arbitrary preliminary witness.
Use SideGaussian on finite wall-shape windows, P204OffWall's
fieldLaw_eq_of_side_restrictions, and PalmFresh to preserve exterior
resampling; Bayes gives the intensity kernel. P206LocalDisintegration
provides s-finite local versions. No system determination or arc resampling
is needed. Keep the stored side and level. -/
def Gap1 : Prop := S43.U6_1a → S10.U6_1c_disk → S10.U6_1c_removal →
  ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling p Q →
    FullSphereGibbs Q → ∀ K : Kernel AuxiliaryField WallSystem,
      IsMarkovKernel K → auxiliaryLaw.compProd K = Q → LoopLocality K

/-- Prove null measurability, not a new exclusion result. For Jordan sides,
characterize ProperBoundaryComponent by a nonempty open portion of the
second frontier inside the first side and a frontier point outside it;
include full-circle arcs with one contact. Use P206SideDomains,
P207ValidRecords, and P208Circle for the countable geometric tests.
P205's measurable normalized lifts and P1014CommonLift cancel the common
shift in the height difference. -/
def Gap2 : Prop :=
  ∀ (p : Bool) (Q R : Measure WallSample),
    PreliminaryCoupling p Q → PreliminaryCoupling p R →
    FullSphereGibbs Q → FullSphereGibbs R →
    ∀ K L : Kernel AuxiliaryField WallSystem,
      IsMarkovKernel K → IsMarkovKernel L →
      auxiliaryLaw.compProd K = Q → auxiliaryLaw.compProd L = R →
      NullMeasurableSet {y | ¬ CountedCrosscut y}
        (pairCampbell (auxiliaryLaw.compProd (K.prod L)))

/-- Extract a positive full intersection record from an actual counted
failure, assuming the two independent locality identities. Use
exists_bad_slot, successive individual finite Palm shape windows, and
P203Kernels; retain second-slot selection as a subprobability and complete
failure to preserve the fresh parent marginal (no joint shape finiteness).
Use locality/Bayes for the exterior record, then JointLocality and
BoundaryComparison for means/traces. Exclude the contained-child case
by local TreeStar and P38 compact containment. -/
def Gap3 : Prop := S43.U6_1a → S43.WholePlane → JointLocality → BoundaryComparison →
  X6.Coalesce → DiskStabilization →
  ∀ (p : Bool) (Q R : Measure WallSample),
    PreliminaryCoupling p Q → PreliminaryCoupling p R →
    FullSphereGibbs Q → FullSphereGibbs R →
    ∀ K L : Kernel AuxiliaryField WallSystem,
      IsMarkovKernel K → IsMarkovKernel L →
      auxiliaryLaw.compProd K = Q → auxiliaryLaw.compProd L = R →
      LoopLocality K → LoopLocality L →
      NullMeasurableSet {y | ¬ CountedCrosscut y}
        (pairCampbell (auxiliaryLaw.compProd (K.prod L))) →
      (¬ ∀ᵐ y ∂pairCampbell (auxiliaryLaw.compProd (K.prod L)), CountedCrosscut y) →
      ∃ (D : SphereSample) (M : SphereIntersection D), 0 < D.P M.G

/-- Move the fixed parent to a bounded chart, transporting the field,
whole record, and failure observation. Choose a pole strictly outside
the parent's closure; only the parent must become bounded. Use
P205.sideChart_spec, P206.side_admissible, GFF conformal covariance and
removability at an interior coordinate pole. Keep the other physical side
and the one-contact arc. -/
def Gap4 : Prop := ∀ (D : SphereSample) (M : SphereIntersection D),
  0 < D.P M.G → ∃ (D' : SphereSample) (M' : SphereIntersection D'),
    S43.BoundedDisk D'.U ∧ D'.Q = onSphere D'.U ∧ 0 < D'.P M'.G

/-- In a bounded parent, select an intersection component with the marked
arc on the positive prime-end ray and retain the discarded field.
Adapt P1097's ChartSelection/RetainedComponent to the physical other side;
P1097.chart_trace, step_le_of_positive_trace and harmonic_excess handle
the harmonic comparison. P1097Endpoint handles coincident endpoints.
The other side can still contain the pole. -/
def Gap5 : Prop := ∀ (D : SphereSample) (M : SphereIntersection D)
    (hb : S43.BoundedDisk D.U), D.Q = onSphere D.U → 0 < D.P M.G →
    ∃ S : P1020.StepRecord (D.asDisk hb), 0 < D.P S.G

/-- Compose the ordinary SLE4 kernel with the complete step record and
retain failure, then choose a deterministic probe. This is exactly the
already assigned P1020.Gap3 interface: reuse P1098's ordinary-side,
kernel-composition and chart-transport work, with its proved
sideProbe_of_openSide and positive_success. No spherical geometry remains. -/
def Gap6 : Prop := ∀ (D : P1020.DiskSample) (S : P1020.StepRecord D),
  0 < D.P S.G → ∃ (D' : P1020.DiskSample) (N : P1020.SideProbe D'), 0 < D'.P N.G

theorem countedExclusion_plan (hD : S10.U6_1c_disk) (hR : S10.U6_1c_removal)
    (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) :
    CountedExclusion := by
  intro hF hW hj hb hw _hx hd p Q R hQ hR' hgQ hgR K L hK hL heK heL
  have hlocalK := h1 hF hD hR p Q hQ hgQ K hK heK
  have hlocalL := h1 hF hD hR p R hR' hgR L hL heL
  have hm := h2 p Q R hQ hR' hgQ hgR K L hK hL heK heL
  by_contra hn
  obtain ⟨D, M, hpos⟩ := h3 hF hW hj hb hw hd p Q R hQ hR' hgQ hgR
    K L hK hL heK heL hlocalK hlocalL hm hn
  obtain ⟨D', M', hb', hQ', hpos'⟩ := h4 D M hpos
  obtain ⟨S, hS⟩ := h5 D' M' hb' hQ' hpos'
  obtain ⟨D'', N, hN⟩ := h6 (D'.asDisk hb') S hS
  obtain ⟨C⟩ := P1099.Gap4_of hF hj D'' N
  exact (ne_of_gt hN) (P1020.sideProbe_null P802.Extremal_of D'' N C)

/-- Exact requested conclusion from six independent gaps and two named
earlier Section 6 regularity statements. -/
theorem Gap2_plan (hD : S10.U6_1c_disk) (hR : S10.U6_1c_removal)
    (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) :
    P1014.Gap2 :=
  Gap2_outline (countedExclusion_plan hD hR h1 h2 h3 h4 h5 h6)

end CriticalFK.P1081
