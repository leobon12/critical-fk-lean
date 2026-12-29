import CriticalFK.I01StatementsActualFields
import CriticalFK.I01StatementsConformalBridge
import CriticalFK.I01DefsOrdinaryKernels
import CriticalFK.I01DefsSharedKind

/-! Ingredients of Sections 8 and 9 on the actual maps which had no statement (task I02, final list of steps):
one embedded input for countably many extractions (pp. 134, 159), Theorem 7.24 for such a family, Proposition 8.5
for the maps with a central loop (p. 150), Proposition 8.7 (pp. 151--153), the ordinary maps as maps of random
size, exact rectangles (p. 149) and whole walls around a compact set (pp. 154, 162). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-! Countably many extractions over one input. -/

section Family
variable {Ω : Type} [MeasurableSpace Ω]

/-- "Put the countably many extractions on common prototype inputs", p.159. Each member has its own sizes and its
own units; tree, sphere, loops, marks, central loop, height and places of the cells are the same at almost every ω. -/
def IsSurfaceFamily (x : ℕ → RawSurfaceData Ω) (T : ℕ → CostUnits) : Prop :=
  ∀ e, IsSurface .free (x e) ∧ (T e).Positive ∧ HasSurfaceLimits (x e) (T e) ∧
    (x e).primary.law = (x 0).primary.law ∧
    ∀ᵐ ω ∂(x 0).primary.law, surfaceInput (x e) ω = surfaceInput (x 0) ω

/-- All conditional profile laws given the full input: member e of the family, cost unit a. -/
def familyVector (g : ReadChart) (x : ℕ → RawSurfaceData Ω) (T : ℕ → CostUnits) (K : Set ℂ) (U : Window)
    (v : FieldInput) : ℕ → S14.KernelVector ℕ (fun _ => LocalProfiles) :=
  fun e => (profileExperiment g (x e) (T e) K U).vector v

end Family

/-- C lists the finitely many values of Y given l, with their conditional weights. -/
def IsAtomLaw {V L Y : Type} [MeasurableSpace V] [MeasurableSpace L] [MeasurableSpace Y]
    (μ : Measure V) (l : V → L) (y : V → Y) (C : S14.AtomCatalogue L Y) : Prop :=
  C.IsMeasurable ∧ (∀ᵐ v ∂μ, C.ValidAt (l v)) ∧
  ∀ A : Set (L × Y), MeasurableSet A →
    μ {v | (l v,y v) ∈ A} = ∫⁻ v, C.law (l v) {z | (l v,z) ∈ A} ∂μ

/-- "After a single countable diagonal extraction of the references", p.134; "common prototype inputs", p.159. For
countably many sequences of perimeters and of units (all offsets, or all contrary extractions) there are one
subsequence of stages and one probability space on which all maps converge to ONE embedded surface. Its law is the one
law which serves all sizes (`IsSharedInput`). The space is standard Borel: the ordinary
extractions draw the maps again on a new space, and "almost every sample has placements such that ..." can be carried
there only from such a space.
from: RawSurfaceExtractionExists (its proof for each e, then conditionally independent given the input),
DecoratedDiagonal, S09.P5_18. -/
def SurfaceFamilyExists : Prop :=
  ∀ (P : ℕ → ℕ → ℝ) (T : ℕ → CostUnits),
    (∀ e, (∀ j, 0 < P e j) ∧ Tendsto (P e) atTop atTop ∧ (T e).Positive) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (x : ℕ → RawSurfaceData Ω) (r : ℕ → ℕ),
      StrictMono r ∧ IsSurfaceFamily x (fun e => (T e).restrict r) ∧
      ∀ e, (x e).primary.scale = P e ∘ r ∧ IsSharedInput (inputLaw (x e))

/-- T7.24, pp.134--135, as it is used in P8.1 (all offsets, pp.139--142) and on p.159 (all contrary extractions).
"A is any countable family of common cost extractions and unit conversions": the members have different sizes, so
T7_24_actual, which has one sequence of sizes, is the case of a constant family. Given the local fields and the
pool of a patch, ONE finite list with weights serves all members and all units at once. Only in the chart `marks`.
from: P7_23_actual, L7_20_kernels_actual, L7_20_readout_actual, SurfaceBlockExtractionExists, FieldInputMeasurable,
UnitReaders (same proof: the limits of cut and tree do not depend on the sizes), S14.KernelVectorBorel,
S14.MeasurableFiniteAtoms, S14.T7_24a.
`IsSurface` fixes it only up to null sets. All members have the input of member 0. -/
def T7_24_family_actual : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : ℕ → RawSurfaceData Ω) (T : ℕ → CostUnits), IsSurfaceFamily x T →
    P1816.MixedPair (inputLaw (x 0)) →
    ∀ (n : ℕ) (K : Fin n → Set ℂ) (U : Fin n → Window), IsPatches K U →
      ∃ κ : Kernel FieldInput (Fin n → Seeds), IsSourcePools .marks (x 0) κ ∧ ∀ i,
        ∃ C : S14.AtomCatalogue (S15.LocalPair (U i) × Seeds)
            (ℕ → S14.KernelVector ℕ (fun _ => LocalProfiles)),
          IsAtomLaw ((fieldInputLaw .marks (x 0)) ⊗ₘ (patchPool κ i))
            (fun v => (S16.localFields (U i) (inputFields .marks v.1),v.2))
            (fun v => familyVector .marks x T (K i) (U i) v.1) C

/-! Section 8.6 for the maps with a central loop. -/

/-- "The argument applies also in the unrestricted area classes" and "the same strict/regularized readings", p.150.
The profiles of the uniformized finite map are those of the limit sphere with its marks at 0, 1, ∞. If the extremal
lengths themselves (unit one) converge at almost every ω, so do the uniformizations; without this clause they only
converge in probability. from: C8_4a, C8_4b, L8_2_similarity_actual, S16.U8_5a, S16.U8_5b, S16.U8_5c, S16.U8_5d,
S16.U8_5e (same proof as P8_5), RawDecoratedRecoupling. -/
def P8_5_surface : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits),
    IsSurface κ x → κ.Shared x → T.Positive → HasSurfaceLimits x T →
    (∀ᵐ ω ∂x.primary.law, surfaceProfiles .finite x T ω = surfaceProfiles .marks x T ω) ∧
    ((∃ a, ∀ j, T.length a j = 1) → ∀ᵐ ω ∂x.primary.law,
      TendstoUniformly (fun j z => primaryCoordinate x.primary ω j z)
        (S16.prescribedNormalization (x.sphere ω).1.2) atTop ∧
      TendstoUniformly (fun j z => (primaryCoordinate x.primary ω j).symm z)
        (S16.prescribedNormalization (x.sphere ω).1.2).symm atTop)

/-- U8.7c, p.152, actual maps. Revealing the central loop does not change the conditional law of the profiles given
the two fields: given the map the loop is drawn by counting with weights which are functions of the fields in the
limit. from: S16.U8_7b, S16.U8_7c, S16.L8_6, P8_5_surface, S03.E3_1a, S03.E3_1b, S09.P5_16, S09.P5_17,
FieldInputMeasurable. -/
def U8_7c_actual : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits),
    IsSurface κ x → κ.Shared x → T.Positive → HasSurfaceLimits x T → ∀ g, g ≠ ReadChart.finite →
    ∀ [IsFiniteMeasure (surfaceLaw g x)] (K : Set ℂ), IsCompact K →
      let Z := fun s : Ω × S10.WallSample => restrictProfiles K (surfaceProfiles g x T s.1)
      let F := fun s : Ω × S10.WallSample => inputFields g (fieldInput x s)
      let C := fun s : Ω × S10.WallSample => (F s,gaugeLoop g (x.sphere s.1))
      ∀ᵐ s ∂surfaceLaw g x, condDistrib Z C (surfaceLaw g x) (C s) = condDistrib Z F (surfaceLaw g x) (F s)

/-- U8.7a, U8.7d and U8.7e, pp.151--153, actual maps. Revealing also the whole tree with all its sources, the marks,
the gauge and the places does not change the conditional law either: the survey enters every macroscopic caller, and
each source is drawn after the map by a law which the fields and the earlier choices fix in the limit.
from: S16.U8_7a, S16.U8_7b, S16.U8_7d, S16.U8_7e, S16.L8_6, S08.P5_11, S09.P5_16, S10.P6_1, P8_5_surface,
FieldInputMeasurable; `IsNeutralEmbedding` for the gauge. -/
def U8_7e_actual : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits),
    IsSurface κ x → κ.Shared x → T.Positive → HasSurfaceLimits x T → ∀ g, g ≠ ReadChart.finite →
    ∀ [IsFiniteMeasure (surfaceLaw g x)] (K : Set ℂ), IsCompact K →
      let Z := fun s : Ω × S10.WallSample => restrictProfiles K (surfaceProfiles g x T s.1)
      let C := fun s : Ω × S10.WallSample =>
        (inputFields g (fieldInput x s),gaugeLoop g (x.sphere s.1))
      ∀ᵐ s ∂surfaceLaw g x,
        condDistrib Z (fieldInput x) (surfaceLaw g x) (fieldInput x s) = condDistrib Z C (surfaceLaw g x) (C s)

/-- P8.7, pp.151--153, actual maps of random size and with exactly n edges. The conditional law of the profiles in K
given the full input is a function of the two fields, and given the two fields the profiles in disjoint
protected balls are independent. `S16.P8_7` asks for a stable sampler; U8_7c_actual and U8_7e_actual supply it.
from: U8_7c_actual, U8_7e_actual, L7_20_product_actual, SurfaceInputMeasurable, FieldInputMeasurable; the first clause
is P8_7_kernels_of. -/
def P8_7_actual : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits),
    IsSurface κ x → κ.Shared x → T.Positive → HasSurfaceLimits x T → ∀ g, g ≠ ReadChart.finite →
    ∀ [IsFiniteMeasure (surfaceLaw g x)],
      let F := fun s : Ω × S10.WallSample => inputFields g (fieldInput x s)
      (∀ K : Set ℂ, IsCompact K →
        let Z := fun s : Ω × S10.WallSample => restrictProfiles K (surfaceProfiles g x T s.1)
        ∀ᵐ s ∂surfaceLaw g x,
          condDistrib Z (fieldInput x) (surfaceLaw g x) (fieldInput x s) =
            condDistrib Z F (surfaceLaw g x) (F s)) ∧
      S16.ProductsGiven (surfaceLaw g x) F
        (fun s i => restrictProfiles (protectedBall i) (surfaceProfiles g x T s.1)) disjointProtectedBalls

theorem P8_7_kernels_of (hc : U8_7c_actual) (he : U8_7e_actual) (κ : SurfaceKind) (Ω : Type)
    [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (hx : IsSurface κ x)
    (hs : κ.Shared x) (hT : T.Positive)
    (hl : HasSurfaceLimits x T) (g : ReadChart) (hg : g ≠ ReadChart.finite)
    [IsFiniteMeasure (surfaceLaw g x)] (K : Set ℂ) (hK : IsCompact K) :
    let Z := fun s : Ω × S10.WallSample => restrictProfiles K (surfaceProfiles g x T s.1)
    let F := fun s : Ω × S10.WallSample => inputFields g (fieldInput x s)
    ∀ᵐ s ∂surfaceLaw g x, condDistrib Z (fieldInput x) (surfaceLaw g x) (fieldInput x s) =
      condDistrib Z F (surfaceLaw g x) (F s) := by
  filter_upwards [hc κ Ω x T hx hs hT hl g hg K hK, he κ Ω x T hx hs hT hl g hg K hK] with s h₁ h₂
  exact h₂.trans h₁

/-! Section 9: the ordinary maps are maps of random size. -/

/-- The units of the ordinary data at offset i along r; extremal lengths keep the unit one. -/
def ordinaryUnits {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (r : ℕ → ℕ) : CostUnits :=
  ⟨fun _ j => x.unit (r j) * S18.weight ξ i,fun _ _ => 1⟩

/-- Lower and upper passage profiles, in the form used for the ordinary data. -/
def surfacePassage {Ω : Type} [MeasurableSpace Ω] (g : ReadChart) (y : RawSurfaceData Ω) (T : CostUnits)
    (ω : Ω) : PassageProfiles :=
  (fun q => (surfaceProfiles g y T ω 0 q).1.1,fun q => (surfaceProfiles g y T ω 0 q).1.2)

/-- "The ordinary prototype class", pp.156--159. The ordinary maps are the maps of random size whose central loop
separates the marks 0 and ∞. So at each offset the joint law of target and passage profiles is that of an actual
surface with a density which reads the target only, and everything of Sections 7 and 8 applies. For countably
many extractions and offsets the surfaces have one common input and one density. The embedding of the limit sphere before
the marks are put at 0, 1, ∞ is not mentioned: an ordinary extraction does not control it.
from: SurfaceFamilyExists, P8_5_surface, S16.L8_6 (the state is a function of its area), OrdinaryProbability,
S09.P5_16, S09.P5_18, S03.E3_1a, S03.E3_1b. -/
def OrdinarySurfaceCompanion : Prop :=
  ∀ (Ω : ℕ → Type) [∀ e, MeasurableSpace (Ω e)] (x : ∀ e, OrdinaryData (Ω e)) (ξ : ℝ) (i : ℕ → ℤ),
    (∀ e, IsOrdinaryExtraction (x e)) →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : ℕ → RawSurfaceData Ω') (r : ℕ → ℕ) (w : MarkedTarget → ℝ≥0∞),
      StrictMono r ∧ IsSurfaceFamily y (fun e => ordinaryUnits (x e) ξ (i e) r) ∧ Measurable w ∧
      ∀ e, (y e).primary.scale = (x e).perimeter (i e) ∘ r ∧ IsSharedInput (inputLaw (y e)) ∧
        (x e).law.map (fun ω => (markedTarget ((x e).limit ω) ((x e).height ω),ordinaryProfiles (x e) ξ (i e) ω)) =
          ((y e).primary.law.map (fun ω => (markedTarget ((y e).sphere ω) ((y e).height ω),
            surfacePassage .marks (y e) (ordinaryUnits (x e) ξ (i e) r) ω))).withDensity (fun v => w v.1)

/-! Two smaller ingredients. -/

/- ExactRectanglesConverge is declared in I01StatementsConformalBridge,
   where the noncircular ConformalInput assembly uses it. -/

/-- "Bounded-side O disks enclose each given compact (use nesting toward infinity)", pp.154,162. The probability that
no whole wall around B lies in the ball of radius R tends to zero. The real field plays no role.
from: S10.P6_1, S43.WholePlane, S43.WholePlaneMobius. -/
def WholeWallExhaustion : Prop :=
  ∀ (h : PlaneField) (B : Set ℂ), Bornology.IsBounded B →
    Tendsto (fun R : ℕ => S10.auxiliaryLaw {J | ¬ ∃ wall side,
      S16.WholeWallAround (h,J) B ⟨Metric.ball 0 R,Metric.isOpen_ball⟩ wall side}) atTop (𝓝 0)

end CriticalFK.I01
