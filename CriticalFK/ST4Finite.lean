import CriticalFK.ST4Common
import CriticalFK.ST1FiniteModel
import CriticalFK.ST1Interfaces

/-! The raw ST1 finite model, with ST3 as the only observable loop space.
No ST1 uniformization, parametrization, probability or measurability theorem
is used to construct these objects. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.ST4

abbrev Sample (n : ℕ+) := Σ c : ST1.F n, ST1.MarkTriple (ST1.representative c).1.val

def sampleMeasure (n : ℕ+) : Measure (Sample n) :=
  ∑ c : ST1.F n,
    ((ST1.FiniteModel.classWeight c : ℝ≥0∞) / ST1.FiniteModel.partitionFunction n) •
      (ST1.markMeasure (ST1.representative c).1.val).map (Sigma.mk c)

/-- A continuous fallback permits genuine pushforwards even before uniformization
existence is proved. `UniformizationExists` rules out that fallback. -/
def uniformization {n : ℕ+} (M : ST1.PlanarMap n) (x : ST1.MarkTriple M.val) :
    C(ST1.FlagSphere M.val, ST3.Sphere) :=
  if h : ∃ f : C(ST1.FlagSphere M.val, ST3.Sphere), ST1.IsNormalized M.val x f
  then h.choose else ContinuousMap.const _ OnePoint.infty

def UniformizationExists : Prop := ∀ (n : ℕ+) (M : ST1.PlanarMap n)
    (x : ST1.MarkTriple M.val),
  ∃! f : C(ST1.FlagSphere M.val, ST3.Sphere), ST1.IsNormalized M.val x f

def UniformizationMeasurable : Prop := ∀ (n : ℕ+) (M : ST1.PlanarMap n),
  Measurable (fun p : ST1.MarkTriple M.val × ST1.FlagSphere M.val =>
    uniformization M p.1 p.2)

def pushedArea {n : ℕ+} (M : ST1.PlanarMap n) (x : ST1.MarkTriple M.val) :
    Measure ST3.Sphere := (ST1.area M.val).map (uniformization M x)

def embeddedArea {n : ℕ+} (M : ST1.PlanarMap n) (x : ST1.MarkTriple M.val) :
    ST3.AreaMeasure := probabilityOr OnePoint.infty (pushedArea M x)

def IsInterfaceLoop {n : ℕ+} (M : ST1.PlanarMap n) (A : Finset (ST1.Edge n))
    (x : ST1.MarkTriple M.val) (c : ST1.Interface M.val A)
    (l : ST3.NonconstantLoop) : Prop :=
  ∃ η : ST3.ParametrizedLoop, Function.Injective η ∧ ST3.loopOf η = l.val ∧
    Set.range η = uniformization M x '' ST1.interfaceTrace M.val A c

/-- One value for EVERY finite interface occurrence. Equal values remain copies.
This is a simultaneous choice, not a filter by size, nesting, or loop value. -/
def finiteLoops {n : ℕ+} (M : ST1.PlanarMap n) (A : Finset (ST1.Edge n))
    (x : ST1.MarkTriple M.val) : Multiset ST3.NonconstantLoop :=
  if h : ∃ f : ST1.Interface M.val A → ST3.NonconstantLoop,
      ∀ c, IsInterfaceLoop M A x c (f c)
  then (Finset.univ : Finset (ST1.Interface M.val A)).val.map h.choose
  else 0

def loopCollection {n : ℕ+} (M : ST1.PlanarMap n) (A : Finset (ST1.Edge n))
    (x : ST1.MarkTriple M.val) : ST3.LoopCollection :=
  ST3.finiteCollection (finiteLoops M A x)

def InterfaceLoopsExist : Prop := ∀ (n : ℕ+) (M : ST1.PlanarMap n)
    (A : Finset (ST1.Edge n)) (x : ST1.MarkTriple M.val),
  ∃ f : ST1.Interface M.val A → ST3.NonconstantLoop,
    ∀ c, IsInterfaceLoop M A x c (f c)

def InterfaceLoopsUnique : Prop := ∀ (n : ℕ+) (M : ST1.PlanarMap n)
    (A : Finset (ST1.Edge n)) (x : ST1.MarkTriple M.val)
    (c : ST1.Interface M.val A) (l k : ST3.NonconstantLoop),
  IsInterfaceLoop M A x c l → IsInterfaceLoop M A x c k → l = k

theorem finiteLoops_card_of (h : InterfaceLoopsExist) {n : ℕ+}
    (M : ST1.PlanarMap n) (A : Finset (ST1.Edge n)) (x : ST1.MarkTriple M.val) :
    (finiteLoops M A x).card = ST1.interfaceCount M.val A := by
  simp [finiteLoops, h n M A x, ST1.interfaceCount]

theorem finiteLoops_representation_of (h : InterfaceLoopsExist) {n : ℕ+}
    (M : ST1.PlanarMap n) (A : Finset (ST1.Edge n)) (x : ST1.MarkTriple M.val) :
    ∃ f : ST1.Interface M.val A → ST3.NonconstantLoop,
      (∀ c, IsInterfaceLoop M A x c (f c)) ∧
      finiteLoops M A x = (Finset.univ : Finset (ST1.Interface M.val A)).val.map f := by
  refine ⟨(h n M A x).choose, (h n M A x).choose_spec, ?_⟩
  simp [finiteLoops, h n M A x]

theorem loopCollection_count {n : ℕ+} (M : ST1.PlanarMap n)
    (A : Finset (ST1.Edge n)) (x : ST1.MarkTriple M.val) (l : ST3.NonconstantLoop) :
    (loopCollection M A x).multiplicity l = (finiteLoops M A x).count l := rfl

def vertexPoint {n : ℕ+} (σ : ST1.Rotation n) (v : ST1.Vertex σ) : ST1.FlagSphere σ :=
  ST1.flagInclusion σ (v.out, false) (ST1.triangleCorner 0)

def embeddedPair {n : ℕ+} (M : ST1.PlanarMap n) (x : ST1.MarkTriple M.val)
    (a : ℝ≥0) (p : ST1.Vertex M.val × ST1.Vertex M.val) : ST3.GraphPoint :=
  ⟨uniformization M x (vertexPoint M.val p.1),
   uniformization M x (vertexPoint M.val p.2),
   a * (ST1.graphDistance M.val p.1 p.2 : ℝ≥0)⟩

/-- (1.2), all ordered pairs, including the diagonal. -/
def distanceGraph {n : ℕ+} (M : ST1.PlanarMap n) (x : ST1.MarkTriple M.val)
    (a : ℝ≥0) : ST3.DistanceGraph where
  carrier := Set.range (embeddedPair M x a)
  isCompact' := (Set.finite_range _).isCompact
  nonempty' := ⟨_, ((ST1.vertexGraph M.val).connectedComponentMk (ST1.root n),
    (ST1.vertexGraph M.val).connectedComponentMk (ST1.root n)), rfl⟩

/-- Maximum over all flags of their spherical diameter; no retained-region cutoff. -/
def flagMesh {n : ℕ+} (M : ST1.PlanarMap n) (x : ST1.MarkTriple M.val) : ℝ≥0 :=
  Real.toNNReal (sSup (Set.range fun t : ST1.Flag n =>
    Metric.diam (Set.range (fun p : ST1.Triangle =>
      uniformization M x (ST1.flagInclusion M.val t p)))))

def labeledValue {n : ℕ+} (M : ST1.PlanarMap n) (A : Finset (ST1.Edge n))
    (x : ST1.MarkTriple M.val) (a : ℝ≥0) : ST3.JointWithMesh :=
  (ST3.jointState (embeddedArea M x) (distanceGraph M x a)
    (loopCollection M A x), flagMesh M x)

def finiteValue {n : ℕ+} (a : ℝ≥0) (s : Sample n) : ST3.JointWithMesh :=
  labeledValue (ST1.representative s.1).1 (ST1.representative s.1).2 s.2 a

def finiteRandom (n : ℕ+) (a : ℝ≥0) : ST3.RandomElement ST3.JointWithMesh :=
  realize (sampleMeasure n) (finiteValue a) defaultJoint

def FiniteMeasureFacts : Prop :=
  (∀ (n : ℕ+) (M : ST1.PlanarMap n), IsProbabilityMeasure (ST1.area M.val) ∧
    (∀ t : ST1.Flag n,
      ST1.area M.val (Set.range (ST1.flagInclusion M.val t)) = (4 * (n : ℝ≥0∞))⁻¹) ∧
    (∀ x, ST1.area M.val {x} = 0) ∧
    (ST1.markMeasure M.val).map Subtype.val = ST1.markProduct M.val ∧
    IsProbabilityMeasure (ST1.markMeasure M.val)) ∧
  (∀ n : ℕ+, IsProbabilityMeasure (sampleMeasure n) ∧
    (sampleMeasure n).map Sigma.fst = ST1.FiniteModel.finiteModelMeasure n) ∧
  (∀ (n : ℕ+) (s : ST1.Decorated n),
    ST1.FiniteModel.finiteModelMeasure n {Quotient.mk (ST1.mapSetoid n) s} =
      (2 : ℝ≥0∞) ^ ST1.ell s.1.val s.2 / ST1.FiniteModel.partitionFunction n)

def FiniteObservablesMeasurable : Prop := ∀ (n : ℕ+) (a : ℝ≥0),
  Measurable (@finiteValue n a)

def FiniteGeometryFacts : Prop :=
  UniformizationExists ∧ UniformizationMeasurable ∧
  InterfaceLoopsExist ∧ InterfaceLoopsUnique ∧
  (∀ (n : ℕ+) (M : ST1.PlanarMap n), (ST1.primalGraph M.val).Connected) ∧
  (∀ (n : ℕ+) (M : ST1.PlanarMap n) (A : Finset (ST1.Edge n)),
    (⋃ c : ST1.Interface M.val A, ST1.interfaceTrace M.val A c) =
      ST1.interfaceBoundary M.val A ∧ ST1.interfaceCount M.val A = ST1.ell M.val A)

def FiniteSetup : Prop :=
  FiniteMeasureFacts ∧ FiniteGeometryFacts ∧ FiniteObservablesMeasurable

theorem embeddedArea_exact_of (h : FiniteMeasureFacts) {n : ℕ+}
    (M : ST1.PlanarMap n) (x : ST1.MarkTriple M.val) :
    (embeddedArea M x : Measure ST3.Sphere) = pushedArea M x := by
  let : IsProbabilityMeasure (ST1.area M.val) := (h.1 n M).1
  exact probabilityOr_exact _ _ (inferInstanceAs
    (IsProbabilityMeasure ((ST1.area M.val).map (uniformization M x))))

theorem uniformization_spec_of (h : UniformizationExists) {n : ℕ+}
    (M : ST1.PlanarMap n) (x : ST1.MarkTriple M.val) :
    ST1.IsNormalized M.val x (uniformization M x) := by
  unfold uniformization
  rw [dite_eq_left (h n M x).exists]
  exact (h n M x).exists.choose_spec

theorem finiteRandom_exact_of (h : FiniteSetup) (n : ℕ+) (a : ℝ≥0) :
    ((finiteRandom n a).law : Measure ST3.JointWithMesh) =
      (sampleMeasure n).map (finiteValue a) :=
  realize_law _ _ _ ⟨(h.1.2.1 n).1, h.2.2 n a⟩

end CriticalFK.ST4
