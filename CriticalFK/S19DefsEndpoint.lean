import CriticalFK.ST4Finite
import CriticalFK.S19DefsBadTimes
import CriticalFK.ST1RandomModel
import CriticalFK.ST2MetricCharts
import CriticalFK.S18Defs
import CriticalFK.S17DefsPorts

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.S19

/-- Positive finite sizes, including all n≥1 without an undefined zero-edge law. -/
def size (n : ℕ) : ℕ+ := ⟨n + 1, Nat.zero_lt_succ n⟩
abbrev FiniteSample (n : ℕ) := ST1.Sample (size n)
abbrev FiniteDart (n : ℕ) := ST1.Dart (size n)

/-- Read the original vertex through its dart occurrence. Different darts
at one vertex give repeated representatives, never different graph vertices. -/
def location {n : ℕ} (s : FiniteSample n) (a : FiniteDart n) : ST1.Sphere :=
  let M := (ST1.representative s.1).1
  ST4.uniformization M s.2 (ST1.vertexPoint M.val ((ST1.vertexGraph M.val).connectedComponentMk a))

def primalDistance {n : ℕ} (s : FiniteSample n) (a b : FiniteDart n) : ℝ :=
  let M := (ST1.representative s.1).1
  ST1.graphDistance M.val ((ST1.vertexGraph M.val).connectedComponentMk a)
    ((ST1.vertexGraph M.val).connectedComponentMk b)

def EndpointFailure (b : ℕ → ℝ) (n : ℕ) (r ε : ℝ) : Set (FiniteSample n) :=
  {s | ∃ u v, ST1.rho (location s u) (location s v) ≤ r ∧ ε * b n < primalDistance s u v}

/-- Quantifier form of lim_{r↓0} limsup_n, not an exchanged double limit. -/
def EndpointContinuity (b : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∀ η > 0, ∃ r > 0, ∀ᶠ n in atTop,
    ST1.sampleMeasure (size n) (EndpointFailure b n r ε) ≤ ENNReal.ofReal η

def DiameterTight (b : ℕ → ℝ) : Prop := ∀ η > 0, ∃ M > 0, ∀ᶠ n in atTop,
  ST1.sampleMeasure (size n) {s | ∃ u v, M * b n < primalDistance s u v} ≤ ENNReal.ofReal η

def AllPairError {n : ℕ} (s : FiniteSample n) (d : ST2.SphereDistance)
    (c b ε : ℝ) : Prop :=
  ∀ u v, |primalDistance s u v / b - c * d (location s u, location s v)| ≤ ε

def VertexDense {n : ℕ} (s : FiniteSample n) (r : ℝ) : Prop :=
  ∀ z : ST1.Sphere, ∃ u, ST1.rho z (location s u) < r

/-- A padded chronological trajectory: curve(t) is the original tip at
min(tau,T(p)*t), and lifetime is tau/T(p). The lifetime is retained separately
so the constant padding is never included in a nonconstancy assertion. -/
structure Trunk where
  curve : C(ℝ, ST1.Sphere)
  lifetime : ℝ
  band : ℕ

instance : TopologicalSpace Trunk := TopologicalSpace.induced
  (fun t : Trunk => (t.curve, t.lifetime, t.band)) inferInstance
instance : MeasurableSpace Trunk := borel Trunk
instance : BorelSpace Trunk := ⟨rfl⟩

def Trunk.Nonconstant (t : Trunk) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ t.lifetime →
    ∃ u ∈ Icc a b, ∃ v ∈ Icc a b, t.curve u ≠ t.curve v

def Trunk.Padded (t : Trunk) : Prop :=
  (∀ r ≤ 0, t.curve r = t.curve 0) ∧
  ∀ r ≥ t.lifetime, t.curve r = t.curve t.lifetime

/-- Explicit topology for a finite retained family: uniform spherical
convergence on each compact time interval AND lifetime convergence. -/
def TrunkConverges (t : ℕ → Trunk) (u : Trunk) : Prop :=
  Tendsto (fun n => (t n).lifetime) atTop (𝓝 u.lifetime) ∧
  ∀ R > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ Icc (-R) R,
    ST1.rho ((t n).curve r) (u.curve r) < ε

/-- Readers for a finite family of actual segment trajectories; primitives
only. The realization relation is a separate statement obligation. -/
structure TrunkReader (n : ℕ) where
  trunks : FiniteSample n → List Trunk
  blue : (s : FiniteSample n) → Fin (trunks s).length → ℝ → FiniteDart n

def ApproximationEvent (R : TrunkReader n) (b ε : ℝ) (K M : ℕ) : Set (FiniteSample n) :=
  {s | ((R.trunks s).filter (fun t => t.band ≤ K)).length ≤ M ∧
    ∀ u : FiniteDart n, ∃ i : Fin (R.trunks s).length,
      (R.trunks s)[i].band ≤ K ∧ ∃ t ∈ Icc 0 (R.trunks s)[i].lifetime,
        primalDistance s u (R.blue s i t) ≤ ε * b}

/-- A finite exceptional set is data, not silently reduced to two marks. -/
structure JointExtraction (Ω : Type) where
  index : ℕ → ℕ
  sample : (n : ℕ) → Ω → FiniteSample (index n)
  field : Ω → ST2.HMinusOne
  metric : Ω → ST2.SphereDistance
  area : Ω → ST3.AreaMeasure
  loops : Ω → ST3.LoopCollection
  identifiedLaw : Measure (ST2.HMinusOne × ST3.AreaMeasure × ST3.LoopCollection)
  excluded : Ω → Finset ST1.Sphere
  factor : ℝ

def JointExtraction.HasMarginals {Ω : Type} [MeasurableSpace Ω]
    (J : JointExtraction Ω) (μ : Measure Ω) : Prop :=
  StrictMono J.index ∧ (∀ n, Measurable (J.sample n) ∧
    μ.map (J.sample n) = ST1.sampleMeasure (size (J.index n))) ∧
  Measurable J.field ∧ Measurable J.metric

/-- The SAME identified field/area/loop law, supplied by P8.5 after the
owners' loop-space identification; no independent recoupling is performed. -/
def JointExtraction.Companions {Ω : Type} [MeasurableSpace Ω]
    (J : JointExtraction Ω) (μ : Measure Ω) : Prop :=
  Measurable J.area ∧ Measurable J.loops ∧
  μ.map (fun ω => (J.field ω, J.area ω, J.loops ω)) = J.identifiedLaw ∧
  ∀ᵐ ω ∂ μ,
    Tendsto (fun n => ST4.embeddedArea (ST1.representative (J.sample n ω).1).1 (J.sample n ω).2) atTop (𝓝 (J.area ω)) ∧
    Tendsto (fun n => ST4.loopCollection (ST1.representative (J.sample n ω).1).1
      (ST1.representative (J.sample n ω).1).2 (J.sample n ω).2) atTop (𝓝 (J.loops ω))

def JointExtraction.Identified {Ω : Type} [MeasurableSpace Ω]
    (J : JointExtraction Ω) (μ : Measure Ω) (b : ℕ → ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n => μ {ω |
    ¬ AllPairError (J.sample n ω) (J.metric ω) J.factor (b (J.index n)) ε ∨
    ¬ VertexDense (J.sample n ω) ε}) atTop (𝓝 0)

example (n : ℕ) : (size n : ℕ) = n + 1 := rfl
example (b : ℕ → ℝ) (h : EndpointContinuity b) (ε η : ℝ)
    (hε : 0 < ε) (hη : 0 < η) : ∃ r > 0, ∀ᶠ n in atTop,
      ST1.sampleMeasure (size n) (EndpointFailure b n r ε) ≤ ENNReal.ofReal η := h ε hε η hη
example (t : Trunk) (h : t.Nonconstant) (a b : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ t.lifetime) :
    ∃ u ∈ Icc a b, ∃ v ∈ Icc a b, t.curve u ≠ t.curve v := h a b ha hab hb

end CriticalFK.S19
