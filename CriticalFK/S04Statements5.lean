import CriticalFK.S04DefsCharts
import CriticalFK.S04Statements4

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.S04

/-- U4.3-approximation, p.38: positive interior smoothing, in one fixed
kernel convention, recovers subcritical length by logarithmic averaging;
bounded endpoint bands vanish. This is fixed-η, not uniform at η=2.
from: U4.2-local-chaos, X-DS-GMC; MoT.S03A1B.length_of_ker. -/
def U4_3_approximation : Prop :=
  ∀ η ∈ Ioo (0:ℝ) 2, ∀ (U : Window) (I : Set ℝ), FlatEdge U I →
    ∀ P : Measure (Fld U), IsProbabilityMeasure P → LocGFFEdge U I P →
      Measurable (edgeLen η I : Fld U → Measure ℝ) ∧
      (∀ᵐ h ∂P, QuantumZipper.IsVagueLimitOnR I (edgeSeq η h) (edgeLen η I h)) ∧
      ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ I →
        Measurable (fun p : ℝ × Fld U => smoothingAverage η p.2 f p.1) ∧
        InProbability P atTop (fun N h => smoothingAverage η h f N)
          (fun h => ∫ x, f x ∂edgeLen η I h) ∧
        ((∀ x, 0 ≤ f x) → ∀ L : ℝ, 0 ≤ L →
          InProbability P atTop (fun N h => smoothingBand η h f N L) (fun _ => 0))

/-- U4.3-transport, pp.38–39: the smoothing error tends uniformly to zero
OVER EVERY chart with the same deterministic localization bounds. Thus a
chart may be chosen using the field. Kernel pullback includes its Jacobian
and is zero outside the actual image collar.
from: U4.3-approximation, X-DS-GMC; Gaussian kernel entropy and Sobolev
remainder bounds. MoT.S03A4.edge_chart is an alternative covariance route. -/
def U4_3_transport : Prop :=
  ∀ (U V : Window) (I J K T : Set ℝ), FlatEdge U J → FlatEdge V I →
    IsCompact K → K ⊆ I → IsCompact T → T ⊆ J →
    ∀ P : Measure (Fld U), IsProbabilityMeasure P → LocGFFEdge U J P →
      ∀ L ε : ℝ, 1 ≤ L → 0 < ε →
        (∀ᶠ t in atTop, MeasurableSet {h : Fld U |
          ∃ c : Collar U V I J, LocalizedCollar K T L c ∧
            ∃ x ∈ K, ε < |kernelError c h t x|}) ∧
        Tendsto (fun t : ℝ => P {h : Fld U |
          ∃ c : Collar U V I J, LocalizedCollar K T L c ∧
            ∃ x ∈ K, ε < |kernelError c h t x|}) atTop (𝓝 0)

/-- U4.3-charge-factor, p.39: general-charge boundary and bulk covariance,
including arbitrary continuous additions. Equalities are simultaneous in
all collar maps on ONE good-field event. The bulk clause is general for
all conformal maps and does not require a flat boundary.
from: U4.3-transport, U4.3-approximation; MoT.S03A4 and Weyl multiplication.
Dilation check: exponents ηq/2-1-η²/4 and ηq-2-η²/2. -/
def U4_3_charge_factor : Prop :=
  (∀ η ∈ Ioo (0:ℝ) 2, boundaryCharge η (Q η) = 0 ∧ bulkCharge η (Q η) = 0) ∧
  (∀ (U : Window) (J : Set ℝ), FlatEdge U J →
    ∀ P : Measure (Fld U), IsProbabilityMeasure P → LocGFFEdge U J P →
      ∀ η ∈ Ioo (0:ℝ) 2, ∀ᵐ h ∂P,
        ∀ (V : Window) (I : Set ℝ) (c : Collar U V I J) (q : ℝ) (u : ℂ → ℝ),
          ContinuousOn u (points V ∪ onLine I) →
          edgeLen η I (chargedField (V := V) q c.map u h) =
            (boundaryPull c (edgeLen η J h)).withDensity (fun x => ENNReal.ofReal
              (‖deriv c.map (x:ℂ)‖ ^ boundaryCharge η q * Real.exp (η*u (x:ℂ)/2)))) ∧
  ∀ U : Window, ∀ P : Measure (Fld U), IsProbabilityMeasure P → LocGFF U P →
    ∀ η ∈ Ioo (0:ℝ) 2, ∀ᵐ h ∂P,
      ∀ (V : Window) (f : ℂ → ℂ) (q : ℝ) (u : ℂ → ℝ),
        Conf f V U → ContinuousOn u (points V) →
        ∀ A : Set ℂ, MeasurableSet A → A ⊆ points V →
          qArea η (chargedField (V := V) q f u h) A =
            ∫⁻ w in f '' A, ENNReal.ofReal
              (‖deriv f (Function.invFun f w)‖ ^ bulkCharge η q *
                Real.exp (η*u (Function.invFun f w))) ∂qArea η h

/-- U4.3-critical-covariance, p.39: for two qualifying marginal field
laws on the SAME sample space, the fixed-field parameter limit gives
critical covariance for their possibly field-dependent actual collar map.
from: U4.3-charge-factor, U4.2-local-chaos, L4.4, L2.2.
Bulk is stated for arbitrary specified S01 limit versions, exactly the
fixed-field convergence used by this general passage; no S01 object is
redefined and no varying-field disk convergence is substituted. -/
def U4_3_critical_covariance : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (U V : Window) (I J : Set ℝ) (H : Ω → Fld U) (K : Ω → Fld V)
      (c : Ω → Collar U V I J),
      FlatEdge U J → Measurable H → Measurable K → MeasurableCollar c →
      LocGFFEdge U J (P.map H) → LocGFFEdge V I (P.map K) →
      (∀ᵐ ω ∂P, PullAdd (c ω).map (fun z => 2*Real.log ‖deriv (c ω).map z‖) (H ω) (K ω)) →
      (∀ᵐ ω ∂P, boundaryCritical V I (K ω) = boundaryPull (c ω) (boundaryCritical U J (H ω))) ∧
      ∀ (A : Fld U → Measure ℂ) (B : Fld V → Measure ℂ),
        LocGFF U (P.map H) → LocGFF V (P.map K) →
        BulkLimitFor U (P.map H) A → BulkLimitFor V (P.map K) B →
        ∀ᵐ ω ∂P, B (K ω) = bulkPull (c ω) (A (H ω))

/-- U4.3-intrinsic-version, p.39: a Borel equivariant boundary measure on
a saturated full-probability set of standard-disk representatives.
The Haar-CLASS probability is concrete; it is not a finite Haar measure.
Measurability is that of the version which is zero off the good set; nothing is
claimed about the essential value elsewhere.
from: U4.3-charge-factor, U4.3-critical-covariance, U4_1_marking (γ<2) and
L4_4_limit (γ=2) for the resampling of the two marks; Haar-class essential-value
construction (compare MoT.S03J2.all_auto). -/
def U4_3_intrinsic_version : Prop :=
  HaarClass automorphismLaw ∧
  (∀ g h : DiskAut, ∀ z ∈ Metric.closedBall (0:ℂ) 1,
    autMap (autComp g h) z = autMap g (autMap h z)) ∧
  ∀ γ : ℝ, Subcritical γ ∨ γ = 2 →
    MeasurableSet (intrinsicGood γ) ∧
    Measurable ((intrinsicGood γ).indicator (intrinsicDiskBoundary γ)) ∧
    (∀ s : ℝ, 0 < s → ∀ᵐ h ∂diskChartLaw γ s,
      h ∈ intrinsicGood γ ∧ intrinsicDiskBoundary γ h = diskChartBoundary γ h) ∧
    ∀ h ∈ intrinsicGood γ, ∀ g : DiskAut,
      autField γ g h ∈ intrinsicGood γ ∧
      intrinsicDiskBoundary γ (autField γ g h) = (intrinsicDiskBoundary γ h).map (autInv g)

end CriticalFK.S04
