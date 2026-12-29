import CriticalFK.I01StatementsActualConversion
import CriticalFK.P513Sphere
import CriticalFK.P513Ordinary

/-! P705: the pieces of `I01.OrdinarySurfaceCompanion` and `I01.OrdinaryKernelConversion`. All are closed propositions
about the actual objects; `P705Plan.lean` lists the ones which are left. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01

/-- What a finite map shows of its limit: area and loops in the chart of its three marks, central loop, height. -/
abbrev Reading := (ST2.SphereProbability × ST3.LoopCollection) × ST3.Loop × ℝ

/-- The same data of the limit sphere, with its marks at 0, 1, ∞. -/
def limitReading (s : S09.SphereMarked) (h : ℝ) : Reading :=
  (((gaugeTarget .marks s.1).1.2,(gaugeTarget .marks s.1).2),gaugeLoop .marks s,h)

/-- Two loops of the collection with a common side area are the same loop. -/
def AreasDistinct (s : S09.SphereSample) : Prop :=
  ∀ i j : ST3.Occurrence s.1.2, ∀ b : Bool,
    (s.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (ST3.occurrenceLoop i) false) =
      (s.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (ST3.occurrenceLoop j) b) →
    ST3.occurrenceLoop i = ST3.occurrenceLoop j

/-- The central loop, in the chart of the marks, has 0 on its bounded side; ∞ is always on the other one. -/
def Splits (L : ST3.Loop) : Prop := pt 0 ∈ S08.sideDomain L false

/-- (R) One Borel reading of finite maps converges to the limit reading, for the ordinary and for the free maps. -/
def ReadingLimits : Prop :=
  ∃ read : ℝ → PalmSample → Reading, (∀ P, Measurable (read P)) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω), IsOrdinaryExtraction x → ∀ i : ℤ,
      ∀ᵐ ω ∂x.law, AreasDistinct (x.limit ω).1 →
        Tendsto (fun j => read (x.perimeter i j) (x.finite i j ω)) atTop
          (𝓝 (limitReading (x.limit ω) (x.height ω)))) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y →
      ∀ᵐ ω ∂y.primary.law,
        TendstoUniformly (fun j z => primaryCoordinate y.primary ω j z)
          (S16.prescribedNormalization (y.sphere ω).1.2) atTop →
        Tendsto (fun j => read (y.primary.scale j) (y.primary.finite j ω)) atTop
          (𝓝 (limitReading (y.sphere ω) (y.height ω)))

/-- (D) Different loops of the critical sphere have different side areas. -/
def DistinctAreas : Prop := ∀ᵐ s ∂S09.sphereSamplingLaw, AreasDistinct s

/-- The marks 0 and 2 lie on different sides of the central loop if and only if it splits 0 from ∞ in the chart of
the marks. Proved in `P705Sides`. -/
def EndsSplit : Prop :=
  ∀ᵐ z ∂S09.sphereMarkedLaw, z.2.2 = false → (OrdinaryEnds z ↔ Splits (gaugeLoop .marks z))

/-- (S) The position of the marks 0 and 2 with respect to the central loop passes to the limit. -/
def SidesLimit : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y →
    ∀ᵐ ω ∂y.primary.law, ∀ᶠ j in atTop,
      (OppositeEnds (y.primary.finite j ω) ↔ OrdinaryEnds (y.sphere ω))

/-- (B) The colour of the first mark passes to the limit: one Borel event of the finite maps ("the first mark lies on the blue
side of the marked loop") becomes `markBlue`, for the ordinary maps at every offset and for the free maps. -/
def BlueLimit : Prop :=
  ∃ B : Set PalmSample, MeasurableSet B ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω), IsOrdinaryExtraction x → ∀ i : ℤ,
      ∀ᵐ ω ∂x.law, ∀ᶠ j in atTop, (x.finite i j ω ∈ B ↔ markBlue (x.limit ω))) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y →
      ∀ᵐ ω ∂y.primary.law, ∀ᶠ j in atTop, (y.primary.finite j ω ∈ B ↔ markBlue (y.sphere ω))

/-- (T) The state with its marks at 0, 1, ∞ is a Borel function of its area. -/
def StateFromArea : Prop :=
  ∃ ρ : ST2.SphereProbability → ST2.State, Measurable ρ ∧
    ∀ᵐ s ∂S09.sphereSamplingLaw, ρ (gaugeTarget .marks s).1.2 = (gaugeTarget .marks s).1

/-- (E) The marks 0 and 2 are separated by some loop, on its false side copy. Proved in `P705Sides`. -/
def SeparatingLoop : Prop :=
  ∀ᵐ s ∂S09.sphereSamplingLaw, ∃ i : ST3.Occurrence s.1.2, OrdinaryEnds (s,ST3.occurrenceLoop i,false)

/-- There is a whole wall of F around B in U. -/
def Enclosed (B : Set ℂ) (U : Window) (F : PlaneField × S10.AuxiliaryField) : Prop :=
  ∃ wall side, S16.WholeWallAround F B U wall side

/-- (W) Affine maps preserve the law of the auxiliary field, off one null set the walls inside U
are a function of the field on U, and to have a
whole wall around a compact is, up to a null set, a Borel property of the auxiliary field. -/
def WallsLocal : Prop :=
  (∀ z a : ℂ, a ≠ 0 → Measurable (fun J : S10.AuxiliaryField =>
      (S10.scalarPullback ⊤ ⊤ (fun w => z + a * w) (S10.localField ⊤ J) : S10.AuxiliaryField)) ∧
    S10.auxiliaryLaw.map (fun J => (S10.scalarPullback ⊤ ⊤ (fun w => z + a * w) (S10.localField ⊤ J) :
      S10.AuxiliaryField)) = S10.auxiliaryLaw) ∧
  (∀ U : Window, ∃ G : Set S10.AuxiliaryField, (∀ᵐ J ∂S10.auxiliaryLaw, J ∈ G) ∧
    ∀ J ∈ G, ∀ J' ∈ G, S10.localField U J = S10.localField U J' →
      ∀ W, S10.Occurs (S10.walls false J) W → W.loop.trace ⊆ onSphere U →
        ∃ V, S10.Occurs (S10.walls false J') V ∧ S10.SameWall W V) ∧
  ∀ (K : Set ℂ) (U : Window), IsCompact K → ∃ E : Set S10.AuxiliaryField, MeasurableSet E ∧
    ∀ᵐ J ∂S10.auxiliaryLaw, ∀ h : PlaneField, Enclosed K U (h,J) ↔ J ∈ E

/-- (L) The joint kernel of all profiles in a compact K, at offset i, is a function of the two fields on U as soon
as some whole wall in U goes around K. -/
def CompactLocality : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryExtractions Ω) (ξ : ℝ) (i : ℤ)
    [IsFiniteMeasure (ordinaryFieldLaw x.val)] (K : Set ℂ) (U : Window), IsCompact K →
      let μ := ordinaryFieldLaw x.val
      let F := ordinaryFields x.val
      let Y := fun ω : OrdinaryFieldSample Ω =>
        ((fun q => (ordinaryProfiles x.val ξ i ω.1).1 (supportCoordinate K q),
          fun q => (ordinaryProfiles x.val ξ i ω.1).2 (supportCoordinate K q)) : PassageProfiles)
      ∃ Q : Kernel (S15.LocalPair U) PassageProfiles, IsMarkovKernel Q ∧
        ∀ᵐ ω ∂μ, Enclosed K U (F ω) → condDistrib Y F μ (F ω) = Q (S16.localFields U (F ω))

/-- (B) In a moved profile only tests with support in one compact set count. Proved in `P705Moved`. -/
def MovedCompact : Prop :=
  ∀ (z a : ℂ) (K : Set ℂ), a ≠ 0 → IsCompact K → ∃ K' : Set ℂ, IsCompact K' ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (y : RawSurfaceData Ω) (T : CostUnits) (g : ReadChart) (ω : Ω) (l q : ℕ),
      movedProfiles z a K (surfaceProfiles g y T ω) l q =
        ⨆ (q' : ℕ) (_ : TestInto z a (testCode (supportCoordinate K q)) (testCode q')) (_ : testSupport q' ⊆ K'),
          surfaceProfiles g y T ω l q'

end CriticalFK.P705
