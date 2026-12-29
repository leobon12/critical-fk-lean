import CriticalFK.ST3CLE
import CriticalFK.ST3Topology
import CriticalFK.P13MeshGeneric
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! The page 5 joint-convergence interface, independent of ST1 and ST2.
Each random element includes its sample space, probability measure and Borel
measurability. Sample spaces may vary with n. No coupling of finite and limiting
models, convergence of marginals, or independence of finite coordinates is
silently assumed. The final universality assertion is a proposition to be
proved after ST1 and ST2 supply the actual random elements. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace CriticalFK.ST3

/-- Weak area topology, Hausdorff graph topology, matching loop topology. -/
def JointState := AreaMeasure × DistanceGraph × LoopCollection

instance jointTopology : TopologicalSpace JointState :=
  inferInstanceAs (TopologicalSpace (AreaMeasure × DistanceGraph × LoopCollection))
instance jointMeasurable : MeasurableSpace JointState := borel JointState
instance jointBorel : BorelSpace JointState := ⟨rfl⟩

def jointState (μ : AreaMeasure) (K : DistanceGraph) (Γ : LoopCollection) : JointState :=
  (μ, K, Γ)

def jointArea (x : JointState) : AreaMeasure := x.1
def jointGraph (x : JointState) : DistanceGraph := x.2.1
def jointLoops (x : JointState) : LoopCollection := x.2.2

theorem jointState_measurable_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Ω → AreaMeasure) (K : Ω → DistanceGraph) (Γ : Ω → LoopCollection) :
    Measurable (fun ω => jointState (μ ω) (K ω) (Γ ω)) ↔
      Measurable μ ∧ Measurable K ∧ Measurable Γ := by
  have := collection_secondCountable
  have : SecondCountableTopology GraphPoint :=
    graphPoint_product_homeomorph.choose.secondCountableTopology
  have hm : jointMeasurable =
      inferInstanceAs (MeasurableSpace (AreaMeasure × DistanceGraph × LoopCollection)) := by
    exact (BorelSpace.measurable_eq (α := AreaMeasure × DistanceGraph × LoopCollection)).symm
  change @Measurable _ _ _ jointMeasurable _ ↔ _
  rw [hm]
  constructor
  · intro h
    exact ⟨measurable_fst.comp h, measurable_fst.comp (measurable_snd.comp h),
      measurable_snd.comp (measurable_snd.comp h)⟩
  · rintro ⟨hμ, hK, hΓ⟩
    exact hμ.prodMk (hK.prodMk hΓ)

theorem jointState_polish : PolishSpace JointState := by
  have := collection_polish
  have : PolishSpace GraphPoint :=
    graphPoint_product_homeomorph.choose.isClosedEmbedding.polishSpace
  let : MetricSpace AreaMeasure := TopologicalSpace.metrizableSpaceMetric AreaMeasure
  have : PolishSpace AreaMeasure := by infer_instance
  let m := TopologicalSpace.upgradeIsCompletelyMetrizable GraphPoint
  let : MetricSpace GraphPoint := m.toMetricSpace
  have : CompleteSpace GraphPoint := m.toCompleteSpace
  have : SecondCountableTopology DistanceGraph := by infer_instance
  have : CompleteSpace (TopologicalSpace.NonemptyCompacts GraphPoint) := by infer_instance
  have : PolishSpace (TopologicalSpace.NonemptyCompacts GraphPoint) := by infer_instance
  exact inferInstanceAs (PolishSpace (AreaMeasure × DistanceGraph × LoopCollection))

/-- A random element carries genuine measurability; every pushforward below
therefore describes a distribution rather than Mathlib's nonmeasurable-map junk. -/
structure RandomElement (E : Type*) [MeasurableSpace E] where
  Sample : Type
  sampleMeasurable : MeasurableSpace Sample
  probability : @ProbabilityMeasure Sample sampleMeasurable
  value : Sample → E
  measurable_value : @Measurable Sample E sampleMeasurable _ value

def RandomElement.law {E : Type*} [MeasurableSpace E]
    (X : RandomElement E) : ProbabilityMeasure E :=
  @ProbabilityMeasure.map X.Sample E X.sampleMeasurable _ X.probability X.value

/-- Every probability law on a Type-valued space has the canonical realization. -/
def RandomElement.ofLaw {E : Type} [MeasurableSpace E]
    (P : ProbabilityMeasure E) : RandomElement E where
  Sample := E
  sampleMeasurable := inferInstance
  probability := P
  value := id
  measurable_value := measurable_id

def RandomElement.map {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (X : RandomElement E) (f : E → F) (hf : Measurable f) : RandomElement F where
  Sample := X.Sample
  sampleMeasurable := X.sampleMeasurable
  probability := X.probability
  value := f ∘ X.value
  measurable_value := hf.comp X.measurable_value

/-- Weak convergence of the laws on the specified measurable/topological space. -/
def ConvergesInLaw {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (X : ℕ → RandomElement E) (Y : RandomElement E) : Prop :=
  Tendsto (fun n => (X n).law) atTop (𝓝 Y.law)

def JointConvergence (X : ℕ → RandomElement JointState)
    (Y : RandomElement JointState) : Prop := ConvergesInLaw X Y

/-- This tests the entire triple. Separate convergence of the three marginals
would not specify the joint limiting dependence. -/
theorem jointConvergence_iff_tests (X : ℕ → RandomElement JointState)
    (Y : RandomElement JointState) :
    JointConvergence X Y ↔ ∀ f : JointState →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f x ∂((X n).law : Measure JointState)) atTop
        (𝓝 (∫ x, f x ∂(Y.law : Measure JointState))) := by
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto

/-- The fourth coordinate is the maximal flag diameter from (1.7). -/
abbrev JointWithMesh := JointState × ℝ≥0

/-- Equations (1.6) and (1.7) in the same joint convergence. -/
def JointConvergenceWithMesh (X : ℕ → RandomElement JointWithMesh)
    (Y : RandomElement JointState) : Prop :=
  Tendsto (fun n => (X n).law) atTop
    (𝓝 (Y.law.map (fun x => (x, (0 : ℝ≥0)))))

def MeshVanishesInProbability (X : ℕ → RandomElement JointWithMesh) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => ((X n).law : Measure JointWithMesh)
      {x | ε < (x.2 : ℝ)}) atTop (𝓝 0)

theorem jointConvergenceWithMesh_iff (X : ℕ → RandomElement JointWithMesh)
    (Y : RandomElement JointState) :
    JointConvergenceWithMesh X Y ↔
      JointConvergence (fun n => (X n).map Prod.fst measurable_fst) Y ∧
      MeshVanishesInProbability X := by
  have := jointState_polish
  let : MetricSpace JointState := TopologicalSpace.metrizableSpaceMetric JointState
  have hmap (n : ℕ) : ((X n).map Prod.fst measurable_fst).law =
      (X n).law.map Prod.fst := by
    let := (X n).sampleMeasurable
    apply Subtype.ext
    exact (Measure.map_map measurable_fst (X n).measurable_value).symm
  simpa only [JointConvergenceWithMesh, JointConvergence, ConvergesInLaw,
    MeshVanishesInProbability, hmap] using P13.mesh_law_iff (fun n => (X n).law) Y.law

/-- ST1 supplies `finite n a` for n>=1; ST2 and independent CLE4 supply `limit`.
The n-th term here is size n+1, hence all positive integers, not a subsequence.
The normalization is deterministic and strictly positive and tends to zero. -/
def JointUniversalityStatement
    (finite : ℕ → ℝ≥0 → RandomElement JointWithMesh)
    (limit : RandomElement JointState) : Prop :=
  ∃ a : ℕ → ℝ≥0, (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
    JointConvergenceWithMesh (fun n => finite (n + 1) (a n)) limit

/-- Independence is from the entire marked surface variable S, not merely
the area measure. The surface may include the field, marks and metric. -/
def HasIndependentCLE4Decoration {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : ProbabilityMeasure Ω) (surface : Ω → S) (Γ : Ω → LoopCollection) : Prop :=
  Measurable surface ∧ Measurable Γ ∧ P.map Γ = cle4Law ∧
    IndepFun surface Γ (P : Measure Ω)

/-- An unconditional witness for independent decoration of any surface law. -/
theorem independent_decoration_exists {S : Type*} [MeasurableSpace S]
    (Q : ProbabilityMeasure S) :
    ∃ P : ProbabilityMeasure (S × LoopCollection),
      P.map Prod.fst = Q ∧ HasIndependentCLE4Decoration P Prod.fst Prod.snd := by
  let P : ProbabilityMeasure (S × LoopCollection) :=
    ⟨(Q : Measure S).prod (cle4Law : Measure LoopCollection), inferInstance⟩
  refine ⟨P, ?_, measurable_fst, measurable_snd, ?_, ?_⟩
  · apply Subtype.ext
    exact (measurePreserving_fst (μ := (Q : Measure S)) (ν := (cle4Law : Measure LoopCollection))).map_eq
  · apply Subtype.ext
    exact (measurePreserving_snd (μ := (Q : Measure S)) (ν := (cle4Law : Measure LoopCollection))).map_eq
  · exact indepFun_prod (μ := (Q : Measure S)) (ν := (cle4Law : Measure LoopCollection))
      measurable_id measurable_id

def independentDecorationLaw {S : Type*} [MeasurableSpace S]
    (Q : ProbabilityMeasure S) : ProbabilityMeasure (S × LoopCollection) :=
  ⟨(Q : Measure S).prod (cle4Law : Measure LoopCollection), inferInstance⟩

theorem independentDecorationLaw_spec {S : Type*} [MeasurableSpace S]
    (Q : ProbabilityMeasure S) :
    HasIndependentCLE4Decoration (independentDecorationLaw Q) Prod.fst Prod.snd := by
  refine ⟨measurable_fst, measurable_snd, ?_, ?_⟩
  · apply Subtype.ext
    exact (measurePreserving_snd (μ := (Q : Measure S))
      (ν := (cle4Law : Measure LoopCollection))).map_eq
  · exact indepFun_prod (μ := (Q : Measure S)) (ν := (cle4Law : Measure LoopCollection))
      measurable_id measurable_id

/-- Build the target triple without identifying it with any finite-model limit. -/
def decoratedState {S : Type*} (area : S → AreaMeasure)
    (metric : S → C(Sphere × Sphere, ℝ≥0))
    (s : S) (Γ : LoopCollection) : JointState :=
  jointState (area s) (metricGraph (metric s)) Γ

theorem decoratedState_measurable {S : Type*} [MeasurableSpace S]
    (area : S → AreaMeasure) (metric : S → C(Sphere × Sphere, ℝ≥0))
    (harea : Measurable area) (hmetric : Measurable metric) :
    Measurable (fun p : S × LoopCollection => decoratedState area metric p.1 p.2) := by
  apply (jointState_measurable_iff _ _ _).mpr
  exact ⟨harea.comp measurable_fst,
    metricGraph_continuous.measurable.comp (hmetric.comp measurable_fst), measurable_snd⟩

/-- A concrete target random element, ready for ST2's surface law and its
measurable area/metric functions. -/
def independentlyDecoratedTarget {S : Type} [MeasurableSpace S]
    (Q : ProbabilityMeasure S) (area : S → AreaMeasure)
    (metric : S → C(Sphere × Sphere, ℝ≥0))
    (harea : Measurable area) (hmetric : Measurable metric) : RandomElement JointState :=
  (RandomElement.ofLaw (independentDecorationLaw Q)).map
    (fun p => decoratedState area metric p.1 p.2)
    (decoratedState_measurable area metric harea hmetric)

end CriticalFK.ST3
