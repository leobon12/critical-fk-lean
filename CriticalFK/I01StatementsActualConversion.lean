import CriticalFK.I01StatementsActualFamilies
import CriticalFK.I01DefsActualShells

/-! "The same kernel versions under all fixed label conversions", p. 139 (task I02, final list of steps). A shell of
centre z, radius r and label i is read by the kernels of the prototype at label i. L7_26_actual compares two scales
in one chart; here the chart is moved by w ↦ z + a w as well. No invariance of the costs is used or claimed. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- The image of c, with some slack, under w ↦ z + a w lies in the region c'. -/
def RegionInto (z a : ℂ) (c c' : RegionCode) : Prop :=
  ∃ k : ℕ, ∀ w : ℂ, pt w ∈ region c (1 / ((k : ℝ) + 1)) → pt (z + a * w) ∈ region c' 0

/-- The same for all ports, the confinement and the marked subpaths of a test. -/
def TestInto (z a : ℂ) (c c' : TestCode) : Prop :=
  List.Forall₂ (RegionInto z a) c.1 c'.1 ∧ RegionInto z a c.2.1 c'.2.1 ∧
  List.Forall₂ (fun t t' => t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧ RegionInto z a t.2.2 t'.2.2) c.2.2 c'.2.2

/-- Profile of the image of the test q. The image of a spherical ball need not be a rational ball, hence the supremum
over all tests which contain the image; both regularized profiles are suprema over shrinking tests, and costs
decrease when a test grows. -/
def movedTest {β : Type} [CompleteLattice β] (z a : ℂ) (v : ℕ → β) (q : ℕ) : β :=
  ⨆ (q' : ℕ) (_ : TestInto z a (testCode q) (testCode q')), v q'

/-- The profiles of all tests in K, transported by w ↦ z + a w. -/
def movedProfiles (z a : ℂ) (K : Set ℂ) (v : SurfaceProfiles) : SurfaceProfiles :=
  fun l q => movedTest z a (v l) (supportCoordinate K q)

/-- The two fields seen through w ↦ z + a w; charge two, additional height τ. This is `S15.zoomPair` on the whole
plane, for a = r > 0. -/
def zoomFields (z a : ℂ) (τ : ℝ) (F : PlaneField × S10.AuxiliaryField) : PlaneField × S10.AuxiliaryField :=
  (shift (MoT.S03F1.comp ⊤ (fun w => z + a * w) F.1) (2 * Real.log ‖a‖ + τ),
    S10.scalarPullback ⊤ ⊤ (fun w => z + a * w) (S10.localField ⊤ F.2))

/-- The closed disk of radius R around c and its image avoid the marks 0 and 1. -/
def FreeDisk (z a c : ℂ) (R : ℝ) : Prop :=
  MarkFree (Metric.closedBall c R) ∧ MarkFree ((fun w : ℂ => z + a * w) '' Metric.closedBall c R)

/-- U8.2-conversion for the actual kernels, p.139, with (7.2) and L7.21. x and y are maps of random size, the scale
of y is asymptotically t times the scale of x, and costs have the same units. Almost every input of x has a partner
among the inputs of y: on U the fields of y are the zoomed fields of x, and the profiles of y in K have the
conditional law which the profiles of x have in the image of K. So the kernels in a shell are among the feasible
choices of the prototype (p.140). Only in the chart `marks`. The kernels are given the FULL input: this stands before P8.5 and P8.7.
from: L7_20_kernels_actual, L7_20_readout_actual, L7_21_kernels_actual, L7_26_actual, E7_2_embedded_actual,
SurfaceBlockExtractionExists, FieldInputMeasurable, S15.U8_2_conversion, S15.U8_2_localclass, S10.P6_1,
S43.WholePlaneMobius, S08.P5_9, S09.P5_18. -/
def U8_2_conversion_actual : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω) (y : RawSurfaceData Ω')
    (T : CostUnits) (t : ℝ), IsSurface .free x → IsSurface .free y → T.Positive → HasSurfaceLimits x T →
    HasSurfaceLimits y T → 0 < t →
    Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t) →
    ∀ [IsFiniteMeasure (surfaceLaw .marks x)] [IsFiniteMeasure (surfaceLaw .marks y)],
    ∀ (z a : ℂ) (K : Set ℂ) (c : ℂ) (R : ℝ), a ≠ 0 → IsCompact K → K ⊆ Metric.ball c R → FreeDisk z a c R →
      let U : Window := ⟨Metric.ball c R,Metric.isOpen_ball⟩
      let X := fun s : Ω × S10.WallSample => movedProfiles z a K (surfaceProfiles .marks x T s.1)
      let Y := fun s : Ω' × S10.WallSample => restrictProfiles K (surfaceProfiles .marks y T s.1)
      ∃ Q : Measure (FieldInput × FieldInput),
        Q.map Prod.fst ≪ fieldInputLaw .marks x ∧ fieldInputLaw .marks x ≪ Q.map Prod.fst ∧
        Q.map Prod.snd ≪ fieldInputLaw .marks y ∧
        ∀ᵐ q ∂Q, S16.localFields U (inputFields .marks q.2) =
            S16.localFields U (zoomFields z a (-Real.log t) (inputFields .marks q.1)) ∧
          condDistrib Y (fieldInput y) (surfaceLaw .marks y) q.2 = condDistrib X (fieldInput x) (surfaceLaw .marks x) q.1

/-- The conversion for the ordinary maps, pp.139, 159--164, after P8.7: kernels given the two fields. A shell (z,a) in
the maps at offset m, read in the units of the offset i, has the kernels of the prototype at offset i, at the field
h(z + a ·) + 2 log|a| + (i-m) log 2. Inside a whole wall they are ONE function of the zoomed fields on U.
from: U8_2_conversion_actual (t = 2^(m-i)), OrdinarySurfaceCompanion, P8_7_actual, L8_8_ordinary_actual,
S10.P6_1 (walls are local), OrdinaryFieldExtension_repaired. -/
def OrdinaryKernelConversion : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryExtractions Ω) (ξ : ℝ) (m i : ℤ)
    [IsFiniteMeasure (ordinaryFieldLaw x.val)] (z a : ℂ) (K : Set ℂ) (c : ℂ) (R : ℝ),
    a ≠ 0 → IsCompact K → FreeDisk z a c R →
      let U : Window := ⟨Metric.ball c R,Metric.isOpen_ball⟩
      let μ := ordinaryFieldLaw x.val
      let F := ordinaryFields x.val
      let Z := fun ω => zoomFields z a (((i:ℝ) - m) * Real.log 2) (F ω)
      let u := ENNReal.ofReal (S18.weight ξ (i - m))
      let Y := fun ω : OrdinaryFieldSample Ω =>
        ((fun q => (ordinaryProfiles x.val ξ i ω.1).1 (supportCoordinate K q),
          fun q => (ordinaryProfiles x.val ξ i ω.1).2 (supportCoordinate K q)) : PassageProfiles)
      let X := fun ω : OrdinaryFieldSample Ω =>
        ((fun q => movedTest z a (ordinaryProfiles x.val ξ m ω.1).1 (supportCoordinate K q) / u,
          fun q => movedTest z a (ordinaryProfiles x.val ξ m ω.1).2 (supportCoordinate K q) / u) : PassageProfiles)
      ∃ Q : Kernel (S15.LocalPair U × S10.Wall × Bool) PassageProfiles, IsMarkovKernel Q ∧
        (∀ᵐ ω ∂μ, ∀ wall side, S16.WholeWallAround (F ω) K U wall side →
          condDistrib Y F μ (F ω) = Q (S16.localFields U (F ω),wall,side)) ∧
        ∀ᵐ ω ∂μ, ∀ wall side, S16.WholeWallAround (Z ω) K U wall side →
          condDistrib X F μ (F ω) = Q (S16.localFields U (Z ω),wall,side)

end CriticalFK.I01
