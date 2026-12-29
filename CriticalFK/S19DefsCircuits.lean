import CriticalFK.ST4Finite
import CriticalFK.S19DefsEndpoint

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S19

def origin {n : ℕ} (s : FiniteSample n) (a : FiniteDart n) :=
  (ST1.vertexGraph (ST1.representative s.1).1.val).connectedComponentMk a

/-- The two half edges in the flag surface, with their original drawing. -/
def halfEdgePoint {n : ℕ} (s : FiniteSample n) (a : FiniteDart n)
    (t : unitInterval) : ST1.Sphere :=
  let M := (ST1.representative s.1).1
  ST4.uniformization M s.2 (ST1.flagInclusion M.val (a, false)
    ⟨((t : ℝ), 0), by exact ⟨t.property.1, le_rfl, by simpa using t.property.2⟩⟩)

def edgeTrace {n : ℕ} (s : FiniteSample n) (a : FiniteDart n) : Set ST1.Sphere :=
  range (halfEdgePoint s a) ∪ range (halfEdgePoint s (ST1.edgeFlip (size n) a))

def circuitTrace {n : ℕ} (s : FiniteSample n) (w : List (FiniteDart n)) : Set ST1.Sphere :=
  ⋃ a ∈ w, edgeTrace s a

/-- Oriented primal edge occurrences, including a one-edge loop. -/
def IsPrimalCircuit {n : ℕ} (s : FiniteSample n) (w : List (FiniteDart n)) : Prop :=
  w ≠ [] ∧ (w.map (origin s)).Nodup ∧ ∀ i < w.length,
    origin s (ST1.edgeFlip (size n) (w.getD i (ST1.root (size n)))) =
      origin s (w.getD ((i + 1) % w.length) (ST1.root (size n)))

def SmallCircuits {Ω : Type} [MeasurableSpace Ω]
    (J : JointExtraction Ω) (μ : Measure Ω) (b : ℕ → ℝ) : Prop :=
  ∀ᵐ ω ∂ μ, ∀ z : ST1.Sphere, ∀ U : Set ST1.Sphere, IsOpen U → z ∈ U →
    ∀ ε > 0, ∀ F : Finset ST1.Sphere, (∀ f ∈ F, f ∉ U) →
      ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∀ᶠ n in atTop,
        ∃ w : List (FiniteDart (J.index n)), ∃ O : Set ST1.Sphere,
          IsPrimalCircuit (J.sample n ω) w ∧ IsOpen O ∧ IsConnected O ∧
          frontier O = circuitTrace (J.sample n ω) w ∧
          {y | ST1.rho z y < r} ⊆ O ∧ closure O ⊆ U ∧
          (w.length : ℝ) ≤ ε * b (J.index n) ∧
          ∀ y ∈ circuitTrace (J.sample n ω) w, ∀ f ∈ F, δ ≤ ST1.rho y f

/-- Short puncture detours, simultaneous at every excluded point. -/
def ShortDetours (d : ST2.SphereDistance) (E : Finset ST1.Sphere) : Prop :=
  ∀ ε > 0, ∃ U : ST1.Sphere → Set ST1.Sphere,
    (∀ z ∈ E, IsOpen (U z) ∧ z ∈ U z ∧
      ∀ x ∈ U z, ∀ y ∈ U z, |d (x, y)| < ε) ∧
    ∀ z ∈ E, ∀ x ∈ frontier (U z), ∀ y ∈ frontier (U z),
      ∃ γ : C(unitInterval, ST1.Sphere), γ 0 = x ∧ γ 1 = y ∧
        (∀ t, γ t ∉ E) ∧ ST2.curveLength d γ < ENNReal.ofReal ε

def PairwiseEndpointControl {Ω : Type} [MeasurableSpace Ω]
    (J : JointExtraction Ω) (μ : Measure Ω) (b : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∀ η > 0, ∃ r > 0, ∀ᶠ n in atTop,
    μ {ω | J.sample n ω ∈ EndpointFailure b (J.index n) r ε} ≤ ENNReal.ofReal η

def TrunkBounds (R : (n : ℕ) → TrunkReader n) (b : ℕ → ℝ) : Prop :=
  ∃ β > 0, ∀ η > 0, ∃ C > 0, ∀ᶠ n in atTop,
    ST1.sampleMeasure (size n) {s | ∃ i : Fin ((R n).trunks s).length,
      ∃ u ∈ Icc 0 ((R n).trunks s)[i].lifetime,
      ∃ v ∈ Icc 0 ((R n).trunks s)[i].lifetime,
        C * b n * Real.exp (-β * ((R n).trunks s)[i].band) <
          primalDistance s ((R n).blue s i u) ((R n).blue s i v)} ≤ ENNReal.ofReal η

def TrunkEquicontinuity (R : (n : ℕ) → TrunkReader n) (b : ℕ → ℝ) : Prop :=
  ∀ K : ℕ, ∀ ε > 0, ∀ η > 0, ∃ r > 0, ∀ᶠ n in atTop,
    ST1.sampleMeasure (size n) {s | ∃ i : Fin ((R n).trunks s).length,
      ((R n).trunks s)[i].band ≤ K ∧
      ∃ u ∈ Icc 0 ((R n).trunks s)[i].lifetime,
      ∃ v ∈ Icc 0 ((R n).trunks s)[i].lifetime, |u-v| ≤ r ∧
        ε * b n < primalDistance s ((R n).blue s i u) ((R n).blue s i v)} ≤ ENNReal.ofReal η

example (n : ℕ) (s : FiniteSample n) : ¬ IsPrimalCircuit s [] := by
  simp [IsPrimalCircuit]
example (n : ℕ) (s : FiniteSample n) : circuitTrace s [] = ∅ := by simp [circuitTrace]

/-- Total reference-graph readout. Nonnegativity/metric character belongs
to ST2; `toNNReal` does not assert that theorem. -/
def referencePoint (d : ST2.SphereDistance) (c : ℝ) (z w : ST1.Sphere) : ST1.GraphPoint :=
  (z, w, Real.toNNReal (c * d (z, w)))

/-- The finite all-pairs graph in the legacy tuple carrier, using the total chart. -/
def finiteDistanceGraph {n : ℕ} (s : FiniteSample n) (a : ℝ≥0) : Set ST1.GraphPoint :=
  let M := (ST1.representative s.1).1
  Set.range fun uv : ST1.Vertex M.val × ST1.Vertex M.val =>
    (ST4.uniformization M s.2 (ST1.vertexPoint M.val uv.1),
     ST4.uniformization M s.2 (ST1.vertexPoint M.val uv.2),
     a * (ST1.graphDistance M.val uv.1 uv.2 : ℝ≥0))

def GraphClose {n : ℕ} (s : FiniteSample n) (d : ST2.SphereDistance)
    (c b ε : ℝ) : Prop :=
  (∀ p ∈ (finiteDistanceGraph s (Real.toNNReal b⁻¹) : Set ST1.GraphPoint),
    ∃ z w, ST1.graphPointDistance p (referencePoint d c z w) < ε) ∧
  (∀ z w, ∃ p ∈ (finiteDistanceGraph s (Real.toNNReal b⁻¹) : Set ST1.GraphPoint),
    ST1.graphPointDistance p (referencePoint d c z w) < ε)

end CriticalFK.S19
