import CriticalFK.I01DefsActualGerms
import CriticalFK.I01StatementsConformalBridge
import CriticalFK.I01DefsSharedInput
import CriticalFK.S12StatementsPrimary

/-! Section 8 (pp. 129--156): closed statements for the ACTUAL experiments (task I02). They replace the
patterns S15.L8_2, U8_4_birth, U8_4_tail, U8_4_rotation, U8_5_advance and S16.L8_8 in all "from:" lines. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- Gauge measurability, p.144. Changing the embedding by an affine map is jointly measurable in the gauge and
the sample, so the gauged laws are not junk. from: MoT.S03F1 pullbacks tested on smooth functions, S10 scalar pullback. -/
def GaugeMeasurable : Prop :=
  ∀ (M : Type) [MeasurableSpace M], Measurable (fun p : GermSample M × AffineGauge => regauge p.2 p.1)

/-- Actual germ laws, p.144. Both canonical laws are probability measures (no fallback kernel, no junk image).
from: FieldCompanionExtension, GaugeMeasurable, S09.P5_18, D7_3 for the charts. -/
def GermLawsActual : Prop :=
  ForActualGerms (fun _ _ μ _ => IsProbabilityMeasure μ ∧ IsProbabilityMeasure (gaugedLaw μ))

/-- U8.4-birth, p.144, actual maps. Two full inputs that share the fields near x share arbitrarily small whole O
disks about x with the same interior kernel, so germ readings have germ-measurable kernels and products at two
points. The comparison record is an OUTPUT: its pair law is the conditional iid law of the actual experiment and
its disks are sides of actual walls. from: S15.U8_4_birth (pattern), S15.U8_4_birth_conditioning (pattern),
S15.U8_4_birth_disintegration, S10.P6_1, S09.P5_16, L7_2_encoding, U7_9b_actual, D7_14_actual, GermLawsActual. -/
def U8_4_birth_actual : Prop :=
  ForActualGerms (fun M _ μ unit => ∀ V : Set ℂ, MeasurableSet V → Bornology.IsBounded V →
    ∃ (D E L W : Type) (_ : MeasurableSpace L) (_ : MeasurableSpace W)
      (b : S15.FreshKernelComparison (GermSample M) D E L W),
      S15.U8_4_birth_conditioning (germDataOf μ unit) b ∧
      BirthDisksAreWalls (germDataOf μ unit) b ∧ S15.U8_4_birth (germDataOf μ unit) b V)

/-- U8.4-tail, p.145, actual maps. The germ of the field pair at almost every fixed point is trivial under the
gauged law, in free area and at area one. from: S15.U8_4_tail (pattern), S15.U8_4_tail_domination,
S15.U8_2_localclass, GermLawsActual, FieldCompanionExtension. -/
def U8_4_tail_actual : Prop :=
  ForActualGerms (fun _ _ μ unit => ∀ V : Set ℂ, MeasurableSet V → Bornology.IsBounded V →
    S15.U8_4_tail (germDataOf μ unit) V)

/-- U8.4-rotation, p.145, actual maps. Turning fields and charts together about a point keeps the null sets of the
gauged law. from: S15.U8_4_rotation (pattern), S15.U8_4_rotation_transport, GaugeMeasurable, GermLawsActual;
the affine gauge has a positive density. -/
def U8_4_rotation_actual : Prop :=
  ForActualGerms (fun _ _ μ unit => ∀ Θ : Set ℝ, S15.U8_4_rotation (germDataOf μ unit) Θ)

/-- L8.2, pp.144--145, actual maps. Bounded germ readings of the limiting extremal-length profiles are
deterministic at almost every point, in the raw experiment in any extracted unit and at area one.
from: S15.L8_2 (pattern), U8_4_birth_actual, S15.U8_4_variance, U8_4_tail_actual, U8_4_rotation_actual;
glue: L8_2_actual_of. -/
def L8_2_actual : Prop :=
  ForActualGerms (fun _ _ μ unit => ∀ (V : Set ℂ) (Θ : Set ℝ), MeasurableSet V → Bornology.IsBounded V →
    Θ.Countable → S15.L8_2 (germDataOf μ unit) V Θ)

/-- L8.2 for the PINNED experiment, the form used on pp.147 and 149--150. A bounded reading Φ of the germ at the
origin, evaluated in the coordinate a(z - x), has ONE value c for every a ≠ 0 (all directions and scales) and
almost every z. No gauge and no rotation of the sample space occurs. Only the raw experiment, with the shared input and the
limits in all three charts: these two carry the argument from the chart `marks`, where the conversion of U8.2 holds, to the
finite chart; the experiment at area one has no such input, and its users get round readings from its unit companion.
from: U8_2_conversion_actual, L7_20_readout_actual, L7_20_kernels_actual, L7_20_product_actual, SurfaceBlockExtractionExists,
ChartsFromInput, FieldCompanionExtension, P5_9, zero-one law of the germ of the fields (P556.Gap1), P1432.Gap2, P557.FrameKernels. -/
def L8_2_similarity_actual : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x → IsSharedInput (inputLaw x) →
    ∀ T : CostUnits, T.Positive → HasSurfaceLimits x T →
    ∀ Φ : GermSample PalmSample → ℝ, Measurable Φ → (∃ B : ℝ, ∀ s, |Φ s| ≤ B) →
      (∀ n, @Measurable (GermSample PalmSample) ℝ
        ((germDataOf (rawGermLaw x) (T.length 0)).localProfileSigma 0 n) inferInstance Φ) →
      ∃ c : ℝ, ∀ a : ℂ, a ≠ 0 → ∀ᵐ z ∂(volume : Measure ℂ), ∀ᵐ s ∂rawGermLaw x, Φ (regauge (recentering a z) s) = c

/-! `U8_5_advance_actual` and `RawRecordExtraction_repaired` stand in I01StatementsActualRecords. -/

/-- L8.8, pp.153--154, exact-area maps, with the repaired supports: the kernels of ALL protected profiles are local,
change by the constant only, and agree on common constant buffers. from: S16.L8_8 (pattern), P8_7,
U8_4_birth_actual, S10.P6_1, FieldCompanionExtension, SmoothKernelComparison (same proof). -/
def L8_8_actual : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ), IsCommonExtractionAt x T →
    ∀ h : HasFieldCompanion x, S16.L8_8 (supportedExperiment x T h)

/-- L8.8, pp.153--154,162, ordinary free-area maps at every offset, repaired supports; used by Section 9.
from: S16.L8_8 (pattern), L8_8_actual, OrdinaryFieldExtension_repaired, P8_7. -/
def L8_8_ordinary_actual : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryExtractions Ω) (ξ : ℝ) (i : ℤ),
    S16.L8_8 (supportedOrdinaryExperiment x.val ξ i)

/-- Products over disjoint protected balls, pp.151--154, ordinary maps, repaired supports.
from: P8_7, L8_8_ordinary_actual, OrdinaryFieldExtension_repaired; pattern S16.ProductsGiven. -/
def OrdinaryProfileProducts_actual : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryExtractions Ω) (ξ : ℝ) (i : ℤ),
    let E := supportedOrdinaryExperiment x.val ξ i
    ∀ h : IsProbabilityMeasure E.law,
      letI := h
      S16.ProductsGiven E.law E.fields (fun ω b => E.output b ω) disjointProtectedBalls

/-- Note 1 of M02, p.127, repaired: the placement must be a measurable function of the sample.
from: S12.D7_3 (pattern); the clause is the last one of IsEarlySpatialExtraction. -/
def VariationalMeasurability_repaired : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω), IsSpatialExtraction x →
    (∀ j, @Measurable Ω C(ST1.Sphere,ST1.Sphere) inferInstance (borel _)
      (fun ω => ⟨x.coordinate ω j,(x.coordinate ω j).continuous⟩)) → ∀ j,
      S12.D7_3 (fun ω q => (variationalArray x ω).value j q.unpair.1 q.unpair.2)

end CriticalFK.I01
