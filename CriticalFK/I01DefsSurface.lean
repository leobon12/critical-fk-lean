import CriticalFK.ST4Finite
import CriticalFK.I01DefsRawSurface
import CriticalFK.I01DefsVariational
import CriticalFK.S16DefsConformal
import CriticalFK.K13Defs

/-! Section 7.4 to 7.6 on the actual maps (pp. 125--137). One record,
`RawSurfaceData`, serves for the freely mixed pair (random size) and for the map
with exactly n edges; only the finite law and the limiting height differ.
"E is sampled from its conditional law given T, independently of all payloads and
readouts" (p. 125) is a property of the extraction: `IsNeutralEmbedding`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- The comparison chart: limit sphere → uniformized finite sphere. -/
def primaryCoordinate {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (ω : Ω) (j : ℕ) : ST1.Sphere ≃ₜ ST1.Sphere :=
  if h : ∃ f : ST1.Sphere ≃ₜ ST1.Sphere, ∀ z,
    f z = ST4.uniformization (ST1.representative (p.finite j ω).2.1.1.1).1
      (p.finite j ω).2.1.1.2 ((p.placement ω j).symm z)
  then h.choose else Homeomorph.refl _

/-- Which rational unions of balls each limit cell meets: a countable reading of
the places of all cells. -/
abbrev Placements := S12.Address → ℕ → Bool

def ballUnion (i : ℕ) : Set ST1.Sphere :=
  region ((Encodable.decode (α := RegionCode) i).getD []) 0

def primaryPlaces {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Placements :=
  fun a i => decide ((p.limit ω).cell a ∩ ballUnion i).Nonempty

def placedCells {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (ω : Ω) : Placements :=
  primaryPlaces x.primary ω

/-- E of p.125: sphere, loops, marks, central loop, height, places of the cells. -/
abbrev EmbeddedPart := (S09.SphereMarked × ℝ) × Placements

/-- X = (T,E), the embedded input. The auxiliary field J is added in `fieldInput`. -/
abbrev SurfaceInput := S12.PrimaryInput × EmbeddedPart

def embeddedPart {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (ω : Ω) : EmbeddedPart :=
  ((x.sphere ω,x.height ω),placedCells x ω)

def surfaceInput {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (ω : Ω) : SurfaceInput :=
  ((x.primary.limit ω).tree,embeddedPart x ω)

/-- The embedded input v with the marks m in place of its own. -/
def withMarks (v : SurfaceInput) (m : Fin 3 → ST1.Sphere) : SurfaceInput :=
  (v.1,((((v.2.1.1.1.1,m),v.2.1.1.2),v.2.1.2),v.2.2))

/-- Given all the rest of the input (tree, state, loops, central loop, height, places) the three marks are independent area points: the law
stays the same when they are drawn again. -/
def FreeMarks (Λ : Measure SurfaceInput) : Prop :=
  (Λ.bind fun v => (ST2.threeAreaMarks (v.2.1.1.1.1.1.2 : Measure ST1.Sphere)).map (withMarks v)) = Λ

/-- Clauses which depend on the law of the embedded input only: the exploration of K13, and the three marks are free area points (as `FreeMarks`
for maps of random size, third clause of `IsSharedInput`). -/
def UnitClause (Λ : Measure SurfaceInput) : Prop := K13.HasExploration Λ ∧ FreeMarks Λ

/-- The finite map with its tape and central loop, WITHOUT the three area marks. -/
abbrev UnmarkedSample := Σ k : ℕ, (ST1.F (ST4.size k) × Seeds) × ST1.Flag (ST4.size k)

def forgetMarks (z : PalmSample) : UnmarkedSample := ⟨z.1,((z.2.1.1.1,z.2.1.2),z.2.2)⟩

/-- The tree and all finite maps with their tapes, without the area marks: these belong to E. With the marks the
clause below would hold for no extraction (H11, 1): the cell in which a mark lies is seen on both sides. -/
def neutralPast {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (ω : Ω) :
    S12.PrimaryInput × (ℕ → UnmarkedSample) :=
  ((x.primary.limit ω).tree,fun j => forgetMarks (x.primary.finite j ω))

/-- p.125. Given T the embedding is drawn without looking at the finite maps. Without
this clause an extraction could hide a passage reading in the embedding, and no
statement before Proposition 8.5 could exclude it. -/
def IsNeutralEmbedding {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) : Prop :=
  ∃ q : Kernel S12.PrimaryInput EmbeddedPart, IsMarkovKernel q ∧
    x.primary.law.map (fun ω => (neutralPast x ω,embeddedPart x ω)) =
      (x.primary.law.map (neutralPast x)) ⊗ₘ q.comap Prod.fst measurable_fst

/-- Both directions of every comparison chart are Borel in the sample. -/
def HasMeasurableCharts {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) : Prop :=
  ∀ j, @Measurable Ω C(ST1.Sphere,ST1.Sphere) inferInstance (borel _)
      (fun ω => ⟨primaryCoordinate p ω j,(primaryCoordinate p ω j).continuous⟩) ∧
    @Measurable Ω C(ST1.Sphere,ST1.Sphere) inferInstance (borel _)
      (fun ω => ⟨(primaryCoordinate p ω j).symm,(primaryCoordinate p ω j).symm.continuous⟩)

/-! The map with exactly n+1 edges and a central loop chosen by its Palm weight. -/

def exactPalmLaw (n : ℕ) (P : ℝ) : Measure PalmSample :=
  S15.weightedPrototype (((finiteLaw n).prod Measure.count).map (Sigma.mk n)) (palmWeight P)

/-- Perimeter unit of the map with n+1 edges; the maximum removes B(1)=0. -/
def unitScale (n : ℕ) : ℝ := max 2 (S03.B (n + 1))

/-- `IsPrimaryExtraction` for exact sizes: the same clauses, another finite law. -/
def IsUnitPrimaryExtraction {Ω : Type} [MeasurableSpace Ω] (n : ℕ → ℕ)
    (x : PrimaryData Ω) : Prop :=
  Tendsto n atTop atTop ∧ x.scale = unitScale ∘ n ∧
  (∀ j, Measurable (x.finite j) ∧ x.law.map (x.finite j) = exactPalmLaw (n j) (x.scale j)) ∧
  S12.D7_1 (primaryExperiment x) ∧
  S12.L7_2_encoding_repaired (primaryExperiment x) ∧
  S12.L7_2_mesh_exact (primaryExperiment x) ∧
  S12.L7_2_joint_repaired (primaryExperiment x) ∧ PrimaryCellComparison x ∧ PrimaryLabels x ∧
  ExplorationMesh x ∧ PrimaryCellsFill x ∧ PrimaryRequests x ∧ PrimaryObservationCauchy x

/-- `IsRawChartExtraction` for exact sizes. The limiting area is one, so the height is 0. The last clause (K13) ties the
tree to the sphere: the tree is an exploration of the marked sphere and its field; and the three marks are free area points. -/
def IsUnitChartExtraction {Ω : Type} [MeasurableSpace Ω] (n : ℕ → ℕ)
    (x : RawSurfaceData Ω) : Prop :=
  IsUnitPrimaryExtraction n x.primary ∧ HasMosaicLimits x.primary ∧
  Measurable x.sphere ∧ Measurable x.height ∧ (∀ᵐ ω ∂x.primary.law, x.height ω = 0) ∧
  (x.primary.law.map x.sphere ≪ S09.sphereMarkedLaw.restrict {z | z.2.2 = false}) ∧
  (S09.sphereMarkedLaw.restrict {z | z.2.2 = false} ≪ x.primary.law.map x.sphere) ∧
  (∀ᵐ ω ∂x.primary.law, x.SpatialComparison ω) ∧
  HasMeasurableCharts x.primary ∧ IsNeutralEmbedding x ∧ UnitClause (x.primary.law.map (surfaceInput x))

/-! Profiles in three charts, for countably many cost units at once. -/

/-- `sphere`: the chart of the limit sphere. `marks`: the same sphere with its three
marks at 0, 1, ∞. `finite`: the uniformized finite map (no comparison map). -/
inductive ReadChart | sphere | marks | finite
  deriving DecidableEq

instance : MeasurableSpace ReadChart := ⊤

def gaugeMap (g : ReadChart) (s : S09.SphereSample) : ST1.Sphere ≃ₜ ST1.Sphere :=
  if g = .marks then S16.prescribedNormalization s.2 else Homeomorph.refl _

/-- Uniformized finite sphere → chart g. `f` is the comparison chart. -/
def stageMap (g : ReadChart) (s : S09.SphereSample) (f : ST1.Sphere ≃ₜ ST1.Sphere) :
    C(ST1.Sphere,ST1.Sphere) :=
  if g = .finite then ContinuousMap.id _ else
    ⟨fun z => gaugeMap g s (f.symm z),(gaugeMap g s).continuous.comp f.symm.continuous⟩

/-- Units of graph distance and of extremal length, for each label and each stage. -/
structure CostUnits where
  passage : ℕ → ℕ → ℝ
  length : ℕ → ℕ → ℝ

def CostUnits.Positive (T : CostUnits) : Prop := ∀ a j, 0 < T.passage a j ∧ 0 < T.length a j

def CostUnits.restrict (T : CostUnits) (r : ℕ → ℕ) : CostUnits :=
  ⟨fun a j => T.passage a (r j),fun a j => T.length a (r j)⟩

/-- Every original walk of the finite map, tested in the chart f. -/
def placedPassage (x : ℕ → Σ k : ℕ, FiniteSample k) (f : ℕ → C(ST1.Sphere,ST1.Sphere))
    (T : ℕ → ℝ) : S12.ObservationArray (fun _ => WalkCode) where
  test j q r := {w | w.Valid (x j).2 ∧ (tests q r).Reads fun t => f j (walkPoint (x j).2 w t)}
  cost j _ w := ENNReal.ofReal ((w.steps.length : ℝ) / T j)

/-- Every curve of the uniformized sphere, tested in the chart f. The area is
multiplied by the unit, so the values are extremal lengths divided by the unit. -/
def placedLength (f : ℕ → C(ST1.Sphere,ST1.Sphere)) (T : ℕ → ℝ) :
    S12.VariationalArray (fun _ : ℕ => ST1.Sphere) where
  area j := ENNReal.ofReal (T j) • S15.roundArea
  family j q r := {γ | (tests q r).Accepts (S12.curveRead ((f j).comp γ))}

/-- Label, test, buffer ↦ (passage cost, extremal length) at one stage. -/
abbrev StageValues := ℕ → ℕ → ℕ → ℝ≥0∞ × ℝ≥0∞

/-- Label, test ↦ lower and upper passage profile, lower and upper length profile. -/
abbrev SurfaceProfiles := ℕ → ℕ → (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞)

def valuesOf (x : ℕ → Σ k : ℕ, FiniteSample k) (f : ℕ → C(ST1.Sphere,ST1.Sphere))
    (T : CostUnits) (j : ℕ) : StageValues := fun a q k =>
  ((placedPassage x f (T.passage a)).value j q k,(placedLength f (T.length a)).value j q k)

def profilesOf (x : ℕ → Σ k : ℕ, FiniteSample k) (f : ℕ → C(ST1.Sphere,ST1.Sphere))
    (T : CostUnits) : SurfaceProfiles := fun a q =>
  (((placedPassage x f (T.passage a)).lowerProfile q,(placedPassage x f (T.passage a)).upperProfile q),
    ((placedLength f (T.length a)).lowerProfile q,(placedLength f (T.length a)).upperProfile q))

section Surface
variable {Ω : Type} [MeasurableSpace Ω]

def surfaceStage (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) : Σ k : ℕ, FiniteSample k :=
  ⟨(x.primary.finite j ω).1,(x.primary.finite j ω).2.1⟩

def surfaceMap (g : ReadChart) (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) :
    C(ST1.Sphere,ST1.Sphere) :=
  stageMap g (x.sphere ω).1 (primaryCoordinate x.primary ω j)

def surfaceValues (g : ReadChart) (x : RawSurfaceData Ω) (T : CostUnits) (j : ℕ) (ω : Ω) :
    StageValues := valuesOf (surfaceStage x ω) (surfaceMap g x ω) T j

def surfaceProfiles (g : ReadChart) (x : RawSurfaceData Ω) (T : CostUnits) (ω : Ω) :
    SurfaceProfiles := profilesOf (surfaceStage x ω) (surfaceMap g x ω) T

/-- In the charts `sphere` and `finite` all readings converge in [0,∞]; in every chart the lower and the upper profile
agree. Nothing is said about the values. In the chart `marks` convergence at a FIXED buffer k is not asked: there the
tests are read with the marks of the ONE limit sphere, but stage j converges together with its own copy of the sphere,
whose marks are only close to the limit marks. So the test of stage j is moved by a small Möbius map, it lies between the
tests with buffers k-1 and k+1, and only the profiles (sup over k) have limits. The value at k can jump, and to exclude
this one would need the limit metric, for which these surfaces are an input. -/
def HasSurfaceLimits (x : RawSurfaceData Ω) (T : CostUnits) : Prop :=
  ∀ g, (∀ j, Measurable (surfaceValues g x T j)) ∧ Measurable (surfaceProfiles g x T) ∧
    (g ≠ .marks → ∀ᵐ ω ∂x.primary.law, ∃ v : StageValues,
      Tendsto (fun j => surfaceValues g x T j ω) atTop (𝓝 v)) ∧
    ∀ᵐ ω ∂x.primary.law, ∀ a q, (surfaceProfiles g x T ω a q).1.1 = (surfaceProfiles g x T ω a q).1.2 ∧
      (surfaceProfiles g x T ω a q).2.1 = (surfaceProfiles g x T ω a q).2.2

/-! The area-one map without a central loop. -/

def spatialMap (g : ReadChart) (x : SpatialData Ω) (ω : Ω) (j : ℕ) : C(ST1.Sphere,ST1.Sphere) :=
  stageMap g (x.limit ω) (x.coordinate ω j)

/-- The unit T depends on the size. Extremal lengths of the exact map have unit one. -/
def sizeUnits (T : ℕ → ℝ) (n : ℕ → ℕ) : CostUnits := ⟨fun _ j => T (n j),fun _ _ => 1⟩

def spatialProfiles (g : ReadChart) (x : SpatialData Ω) (T : ℕ → ℝ) (ω : Ω) : SurfaceProfiles :=
  profilesOf (fun j => ⟨x.index j,x.finite j ω⟩) (spatialMap g x ω) (sizeUnits T x.index)

/-- p.126, "including after removing Palm weights". The exact map with a central loop,
explored along the same sizes; its limit law is the limit law of x with a density
which reads the limit sphere and ONE bit, the colour of the loops: the marked side of y is the bounded one, so its
colour is fixed by the finite map, and the density is the sum of the Palm weights of the loops of this colour. `c'` is the bit seen from y, `c` the same bit for x. So every conclusion about kernels given
sphere and colour passes from y to x. -/
def HasUnitCompanion (x : SpatialData Ω) (T : ℕ → ℝ) : Prop :=
  ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (c : Ω → Bool) (c' : S09.SphereMarked → Bool)
    (w : S09.SphereSample × Bool → ℝ≥0∞),
    IsUnitChartExtraction x.index y ∧ HasSurfaceLimits y (sizeUnits T x.index) ∧ Measurable c ∧ Measurable c' ∧
    Measurable w ∧ (∀ᵐ ω ∂x.law, w (x.limit ω,c ω) ≠ 0 ∧ w (x.limit ω,c ω) ≠ ∞) ∧
    y.primary.law.map (fun ω => (((y.sphere ω).1,c' (y.sphere ω)),
        fun g => surfaceProfiles g y (sizeUnits T x.index) ω)) =
      (x.law.map (fun ω => ((x.limit ω,c ω),fun g => spatialProfiles g x T ω))).withDensity
        (fun r => w r.1)

end Surface

theorem gaugeMap_sphere (s : S09.SphereSample) : gaugeMap .sphere s = Homeomorph.refl _ := by
  simp [gaugeMap]

theorem stageMap_finite (s : S09.SphereSample) (f : ST1.Sphere ≃ₜ ST1.Sphere) :
    stageMap .finite s f = ContinuousMap.id _ := by simp [stageMap]

theorem unitScale_pos (n : ℕ) : 0 < unitScale n := lt_max_of_lt_left two_pos

end CriticalFK.I01
