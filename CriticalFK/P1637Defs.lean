import CriticalFK.P1599Defs
import CriticalFK.I01DefsSharedInput
import CriticalFK.K14Shown
import CriticalFK.P661Clauses

/-! P1637: definitions for `P1599.Gap1`: ONE extraction along all sizes 1, 2, 3, ... at once, built from the pair of limit fans.
Order: fans and unmarked maps, embedding from its law given the tree, placements, last the three finite marks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1637
open I01 S48

section fans
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Sign of the central loop, common length, two fans (`false` is blue). -/
abbrev Core (Z : Type) := Bool × ℝ × (Bool → Z)

def coreLaw (Φ : FanSpace T Z) : Measure (Core Z) := fairBit.prod (pairFanLaw Φ)

/-- The tree of the pair of fans. -/
def coreTree (Φ : FanSpace T Z) (q : Core Z) : S12.PrimaryInput := fun A => .inr (P661.treeLim Φ q A)

/-- The root disk of one side. -/
def rootDisk (Φ : FanSpace T Z) (q : ℝ × (Bool → Z)) (side : Bool) : LoopDisk := T.disk (Φ.node (q.2 side) [])

/-- The blue disk is embedded with the orientation of the sphere. (`Welded` alone is also satisfied by the mirror image.) -/
def Upright (e : Bool → S08.SphereClosureMap) : Prop :=
  ∃ h : ST1.Sphere ≃ₜ ST1.Sphere, ContinuousMap.Homotopic ⟨h, h.continuous⟩ (ContinuousMap.id _) ∧
    ∀ w, e false w = h (OnePoint.some w.1)

/-- The closed cell of the tree address A in the glued sphere. -/
def gluedCell (Φ : FanSpace T Z) (q : ℝ × (Bool → Z)) (e : Bool → S08.SphereClosureMap) (A : S12.Address) : Set ST1.Sphere :=
  S08.closureExtension (e (P661.sideOf A).1) ''
    (Φ.view (q.2 (P661.sideOf A).1) (P661.sideOf A).2 '' Metric.closedBall 0 1)

/-- The marked sphere E is the sphere glued from the two disks by e: area, loops with lengths, central loop with its blue
side inside, height, places of the cells. Nothing is said about the three marks. Lengths and area of the sphere are normalized
to total area one; the true total area is exp(2h). -/
structure Fits (Φ : FanSpace T Z) (q : ℝ × (Bool → Z)) (e : Bool → S08.SphereClosureMap) (E : EmbeddedPart) : Prop where
  total : ∑ side, q.1 ^ 2 * (rootDisk Φ q side).totalArea = Real.exp (2 * E.1.2)
  area : ENNReal.ofReal (Real.exp (2 * E.1.2)) • (E.1.1.1.1.1.2 : Measure ST1.Sphere) =
    ∑ side, ENNReal.ofReal (q.1 ^ 2) • (rootDisk Φ q side).area.map (S08.closureExtension (e side))
  flag : E.1.1.2.2 = false
  central : E.1.1.2.1.trace = S08.closureExtension (e false) '' Metric.sphere 0 1
  sides : ∀ side, S08.closureExtension (e side) '' Metric.ball 0 1 = S08.sideDomain E.1.1.2.1 side
  length : S09.intrinsicLength E.1.1.1.1.1 E.1.1.2.1 * Real.exp E.1.2 = q.1
  simple : E.1.1.1.1.2.IsSimpleDisjoint
  loops : ∃ b : ((Σ side, ST3.Occurrence (rootDisk Φ q side).2) ⊕ Unit) ≃ ST3.Occurrence E.1.1.1.1.2,
    ST3.occurrenceLoop (b (.inr ())) = E.1.1.2.1 ∧
    ∀ i : Σ side, ST3.Occurrence (rootDisk Φ q side).2,
      (ST3.occurrenceLoop (b (.inl i))).trace =
        S08.closureExtension (e i.1) '' {z | OnePoint.some z ∈ (ST3.occurrenceLoop i.2).trace} ∧
      S09.intrinsicLength E.1.1.1.1.1 (ST3.occurrenceLoop (b (.inl i))) * Real.exp E.1.2 =
        q.1 * cutLength (rootDisk Φ q i.1).1.1 (ST3.occurrenceLoop i.2)
  cells : ∀ A i, E.2 A i = decide (gluedCell Φ q e A ∩ ballUnion i).Nonempty

/-- E is glued from the pair q by some weld. -/
def Glued (Φ : FanSpace T Z) (q : Core Z) (E : EmbeddedPart) : Prop :=
  ∃ e, Welded Φ q.2 e ∧ Upright e ∧ Fits Φ q.2 e E

end fans

/-! Marks and frame. -/

def marksOf (E : EmbeddedPart) : Fin 3 → ST1.Sphere := E.1.1.1.2
def areaOf (E : EmbeddedPart) : Measure ST1.Sphere := E.1.1.1.1.1.2
/-- E without its marks. -/
def erase (E : EmbeddedPart) : EmbeddedPart := ((((E.1.1.1.1,fun _ => OnePoint.infty),E.1.1.2),E.1.2),E.2)

/-- Given everything else, the marks of E are three independent area points. -/
def FreeMarks (μ : Measure EmbeddedPart) : Prop :=
  ∀ A B, MeasurableSet A → MeasurableSet B →
    μ {E | erase E ∈ A ∧ marksOf E ∈ B} = ∫⁻ E in erase ⁻¹' A, ST2.threeAreaMarks (areaOf E) B ∂μ

/-- The same, also given the reading n. -/
def FreeMarksGiven {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] (μ : Measure Ω) (n : Ω → S) (E : Ω → EmbeddedPart) :
    Prop :=
  ∀ C A B, MeasurableSet C → MeasurableSet A → MeasurableSet B →
    μ {ω | n ω ∈ C ∧ erase (E ω) ∈ A ∧ marksOf (E ω) ∈ B} =
      ∫⁻ ω in {ω | n ω ∈ C ∧ erase (E ω) ∈ A}, ST2.threeAreaMarks (areaOf (E ω)) B ∂μ

/-! Official definitions (`I01DefsSharedInput`) under their old names. -/
export I01 (redMass thirdRed EvenRed)

/-- What the chart g shows of the marked sphere: state, loops, central loop with the colour of the point 0, height, and the places of
all cells. This is `I01.viewOf` without the tree (`viewOf` does not use the tree for these parts). -/
def faceOf (g : ReadChart) (E : EmbeddedPart) : MarkedTarget × Placements :=
  let w := viewOf g ((fun _ => .inl ()),E)
  (w.1,w.2.2)

/-- The frame 0, 1, ∞ of the chart consists of three fresh area points, the third one conditioned to lie on the red side; so it
agrees with the three marks on the event `thirdRed`, up to the density. It is `I01.EvenRed` without the tree. -/
def EvenFace (μ : Measure EmbeddedPart) : Prop :=
  (μ.map (faceOf .sphere)).withDensity (fun w => redMass w.1) = (μ.restrict thirdRed).map (faceOf .marks)

/-- Embeddings of the pair of fans, drawn from the pair. -/
structure IsEmbedding {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} (Φ : FanSpace T Z)
    (K : Kernel (Core Z) EmbeddedPart) : Prop where
  markov : IsMarkovKernel K
  glued : ∀ᵐ s ∂(coreLaw Φ ⊗ₘ K), Glued Φ s.1 s.2
  small : (coreLaw Φ ⊗ₘ K).map (fun s => s.2.1) ≪ pairContinuumClass
  large : pairContinuumClass ≪ (coreLaw Φ ⊗ₘ K).map (fun s => s.2.1)
  marks : ∀ᵐ q ∂coreLaw Φ, FreeMarks (K q)
  face : ∀ᵐ q ∂coreLaw Φ, EvenFace (K q)

/-! Surfaces before their marks are placed. -/

section surfaces
variable {Ω : Type} [MeasurableSpace Ω]

/-- `RawSurfaceData.SpatialComparison` without the three marks; placements positive from some size on. -/
structure BareSpatial (x : RawSurfaceData Ω) (ω : Ω) : Prop where
  positive : ∀ᶠ j in atTop, S09.PositivePlacement (x.finiteMarked j ω).1 (x.primary.placement ω j)
  mesh : S09.placedFlagMesh (fun j => (x.finiteMarked j ω).1) (x.primary.placement ω)
  area : S09.FiniteWeakly (fun j => S09.placedArea (x.finiteMarked j ω).1 (x.primary.placement ω j))
    ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere)
  loops : S09.FullLoopComparison (fun j => (x.finiteMarked j ω).1) (x.sphere ω).1 (x.primary.placement ω)
  central : ∃ η : ℕ → ST3.ParametrizedLoop, (∀ j, Function.Injective (η j) ∧ range (η j) =
      x.primary.placement ω j '' ST1.interfaceTrace (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val
        (ST1.representative (x.primary.finite j ω).2.1.1.1).2 (markedLoop (x.primary.finite j ω)).loop) ∧
    Tendsto (fun j => ST3.dLoop (ST3.loopOf (η j)) (x.sphere ω).2.1) atTop (𝓝 0) ∧
    ∀ side, Tendsto (fun j => (S09.placedArea (x.finiteMarked j ω).1 (x.primary.placement ω j)
        (S08.sideDomain (ST3.loopOf (η j)) side)).toReal) atTop
      (𝓝 (((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) (S08.sideDomain (x.sphere ω).2.1 side)).toReal)
  filling : ∀ side, Tendsto (fun j => S09.markedFillingArea (x.finiteMarked j ω) side) atTop
    (𝓝 (((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) (S08.sideDomain (x.sphere ω).2.1 side)).toReal)
  degree : Tendsto (fun j => (S09.markedDegree (x.finiteMarked j ω) : ℝ) / S03.B (x.finiteMarked j ω).1.1) atTop
    (𝓝 (S09.intrinsicLength (x.sphere ω).1.1.1 (x.sphere ω).2.1))
  unit : Tendsto (fun j => pairAreaUnit (x.primary.scale j) * (2 * ((x.primary.finite j ω).1 + 1) : ℝ)) atTop
    (𝓝 (Real.exp (2 * x.height ω)))

/-- Tree and finite maps. -/
def mapsRead (x : RawSurfaceData Ω) (ω : Ω) : S12.PrimaryInput × (ℕ → PalmSample) :=
  ((x.primary.limit ω).tree,fun j => x.primary.finite j ω)

/-- Tree, finite maps and both directions of the charts. -/
def chartsRead (x : RawSurfaceData Ω) (ω : Ω) : S12.PrimaryInput × (ℕ → PalmSample × P1599.MapPair) :=
  ((x.primary.limit ω).tree,fun j => (x.primary.finite j ω,
    (⟨primaryCoordinate x.primary ω j,(primaryCoordinate x.primary ω j).continuous⟩,
      ⟨(primaryCoordinate x.primary ω j).symm,(primaryCoordinate x.primary ω j).symm.continuous⟩)))

/-- An extraction except for the marks (the finite maps carry some marks, which are not near those of the sphere), without
measurable charts. The marks of the sphere are free, given the maps. -/
structure Bare (x : RawSurfaceData Ω) : Prop where
  primary : IsPrimaryExtraction x.primary
  past : ∀ a, primaryPast x.primary a ≤ ‹MeasurableSpace Ω›
  sources : Measurable fun ω => (x.primary.limit ω).sources
  sphere : Measurable x.sphere
  height : Measurable x.height
  small : x.primary.law.map (fun ω => (x.sphere ω,x.height ω)) ≪ pairContinuumClass
  large : pairContinuumClass ≪ x.primary.law.map (fun ω => (x.sphere ω,x.height ω))
  neutral : IsNeutralEmbedding x
  explored : K13.HasExploration (x.primary.law.map (surfaceInput x))
  marks : FreeMarksGiven x.primary.law (mapsRead x) (embeddedPart x)
  spatial : ∀ᵐ ω ∂x.primary.law, BareSpatial x ω

/-- The same with measurable charts, all of them positive, and marks which are free also given the charts. -/
structure Charted (x : RawSurfaceData Ω) : Prop extends Bare x where
  charts : HasMeasurableCharts x.primary
  positive : ∀ᵐ ω ∂x.primary.law, ∀ j, S09.PositivePlacement (x.finiteMarked j ω).1 (x.primary.placement ω j)
  chartMarks : FreeMarksGiven x.primary.law (chartsRead x) (embeddedPart x)

end surfaces

/-- The placement data of a surface with a pair q and a weld e, in the form of P661. -/
def rawOf {Ω Z : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (q : Ω → Core Z) (e : Ω → Bool → S08.SphereClosureMap) :
    P661.Raw Z Ω := ⟨x.primary.law,x.primary.scale,x.primary.finite,q,e,x.primary.placement⟩

/-! The pieces. -/

/-- `S48.PairPlacement` along the whole sequence, without passing to a subsequence. -/
def PlacedAll : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → Φ.start = none → ∀ P : ℕ → ℝ, (∀ j, 0 < P j) → Tendsto P atTop atTop →
    ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (R : P661.Raw Z Y),
      IsProbabilityMeasure R.law ∧ R.scale = P ∧ (∀ j, Measurable (R.x j) ∧ R.law.map (R.x j) = pairLaw (P j)) ∧
      Measurable R.q ∧ R.law.map R.q = coreLaw Φ ∧
      (∀ᵐ y ∂(R.law), 0 < (R.q y).2.1 ∧ Welded Φ (R.q y).2 (R.e y) ∧ Upright (R.e y) ∧ P661.Placed Φ R y) ∧
      PairSpatialEstimates Φ R.law R.scale R.x (fun y => (R.q y).2) R.e R.H

/-- Last clause: the exact law of sphere, central loop, colour and height, for `I01.IsSharedInput`. -/
def EmbeddingExists : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → Φ.start = none →
      ∃ K : Kernel (Core Z) EmbeddedPart, IsEmbedding Φ K ∧ P1816.MixedShown ((coreLaw Φ ⊗ₘ K).map Prod.snd)

/-- Two pairs of fans with the same tree are glued to the same spheres. -/
def TreeDetermines : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → Φ.start = none →
    ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (μ : Measure Y) (q q' : Y → Core Z), Measurable q → Measurable q' →
      μ.map q = coreLaw Φ → μ.map q' = coreLaw Φ → (∀ᵐ y ∂μ, coreTree Φ (q y) = coreTree Φ (q' y)) →
      ∀ᵐ y ∂μ, ∀ E, Glued Φ (q' y) E → Glued Φ (q y) E

def SpatialFromPlaced : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → Φ.start = none →
    ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (x : RawSurfaceData Y) (q : Y → Core Z)
      (e : Y → Bool → S08.SphereClosureMap), IsPrimaryExtraction x.primary → Measurable q →
      x.primary.law.map q = coreLaw Φ →
      (∀ᵐ y ∂x.primary.law, 0 < (q y).2.1 ∧ Welded Φ (q y).2 (e y) ∧ Upright (e y) ∧ P661.Placed Φ (rawOf x q e) y ∧
        Fits Φ (q y).2 (e y) (embeddedPart x y)) →
      ∀ᵐ y ∂x.primary.law, BareSpatial x y

/-- Same scales and same law of the embedded input. -/
def SameInput {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') : Prop :=
  y.primary.scale = x.primary.scale ∧ y.primary.law.map (surfaceInput y) = x.primary.law.map (surfaceInput x)

def ChartsChosen : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : RawSurfaceData Ω), Bare x →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (y : RawSurfaceData Ω'), SameInput x y ∧ Charted y

def MarksPlaced : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : RawSurfaceData Ω), Charted x →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (y : RawSurfaceData Ω'), SameInput x y ∧
      IsRawChartExtraction y ∧ (∀ a, primaryPast y.primary a ≤ ‹MeasurableSpace Ω'›) ∧
      Measurable fun ω => (y.primary.limit ω).sources

end CriticalFK.P1637
