import CriticalFK.S20DefsTests

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S20

instance : TopologicalSpace TangentRecord :=
  TopologicalSpace.induced (fun w => (w.windows, w.offsets, w.oscillation)) inferInstance

def directionSign (b : Bool) : ℤ := if b then 1 else -1

/-- Actual finite-word observations at all rational annuli. The origin itself
is excluded from the J1 windows; its oscillation uses compact [0,infinity]. -/
def observeTangent (X : IntegerPath) (t : ℤ) (r P : ℝ) : TangentRecord where
  windows j b :=
    let start := ⌊windowInner j * r⌋
    GMCTilings.stepPath (Real.toNNReal (1 / r)) fun k =>
      WithLp.toLp 2 (fun a : Fin 2 =>
        ((X (t + directionSign b * (start + k)) a -
          X (t + directionSign b * start) a : ℤ) : ℝ) / P)
  offsets j b a :=
    ((((X (t + directionSign b * ⌊windowInner j * r⌋) a - X t a : ℤ) : ℝ) / P : ℝ) : EReal)
  oscillation j := ENNReal.ofReal
    (((Finset.Icc (-⌈windowInner j * r⌉) ⌈windowInner j * r⌉).sup fun k =>
      (Finset.univ : Finset (Fin 2)).sup fun a => (X (t + k) a - X t a).natAbs : ℕ) / P)

/-- Original finite-word experiments can have additional decorations. Their
raw-word likelihood and spatial Markov properties are separate input lemmas,
not hypotheses hidden in this data structure. -/
structure MainExperiment (Ω : Type*) [MeasurableSpace Ω] where
  original : ℕ → Measure Ω
  path : ℕ → Ω → IntegerPath
  bad : ℕ → Ω → Finset ℤ
  candidates : ℕ → Finset ℤ
  parameters : ℕ → LargeParameters

def liftEvent {Ω : Type*} [MeasurableSpace Ω]
    (c : ScaleParameters) (E : MainExperiment Ω) (n : ℕ) : Set Ω :=
  {ω | Real.exp (c.exponents.tau * (c.exponents.b - 1) * (E.parameters n).N) <
    ((E.bad n ω).card : ℝ)}

def liftedLaw {Ω : Type*} [MeasurableSpace Ω]
    (c : ScaleParameters) (E : MainExperiment Ω) (n : ℕ) :
    Measure (Ω × (Fin c.moment → ℤ)) :=
  badAddressLift (E.original n) (liftEvent c E n) (E.bad n) c.moment

def typicalLaw {Ω : Type*} [MeasurableSpace Ω]
    (c : ScaleParameters) (E : MainExperiment Ω) (n : ℕ) :
    Measure ((Ω × (Fin c.moment → ℤ)) × ℤ) :=
  (liftedLaw c E n).prod (uniformOn (logLevels c (E.parameters n)))

def tangentReading {Ω : Type*} [MeasurableSpace Ω]
    (c : ScaleParameters) (E : MainExperiment Ω) (n : ℕ)
    (z : (Ω × (Fin c.moment → ℤ)) × ℤ) : Fin c.moment → TangentRecord :=
  fun a => observeTangent (E.path n z.1.1) (z.1.2 a)
    (tangentTime (E.parameters n) (Real.log c.shellRatio * z.2))
    (tangentPerimeter (E.parameters n) (Real.log c.shellRatio * z.2))

def IsTypicalLimit {Ω : Type*} [MeasurableSpace Ω]
    (c : ScaleParameters) (E : MainExperiment Ω)
    (φ : ℕ → ℕ) (μ : Measure (Fin c.moment → TangentRecord)) : Prop :=
  StrictMono φ ∧ S03.WeakLimit
    (fun n => (typicalLaw c E (φ n)).map (tangentReading c E (φ n))) μ

/-- All fixed integer shifts are observed jointly, before taking a limit. -/
def shiftedTangentReading {Ω : Type*} [MeasurableSpace Ω]
    (c : ScaleParameters) (E : MainExperiment Ω) (n : ℕ)
    (z : (Ω × (Fin c.moment → ℤ)) × ℤ) : ℤ → Fin c.moment → TangentRecord :=
  fun h => tangentReading c E n (z.1, z.2 + h)

def tangentAt (w : TangentRecord) (b : S21.Bit) (left : Bool) (t : ℝ) : EReal :=
  let j := ⌈t⌉₊ + ⌈1 / t⌉₊ + 1
  let u := Real.toNNReal (t - windowInner j)
  w.offsets j b.forward b.coordinate +
    ((if left then Function.leftLim (fun v => w.windows j b.forward v b.coordinate) u
      else w.windows j b.forward u b.coordinate : ℝ) : EReal)

def DilationCoherent (R : ℕ) (w : ℤ → TangentRecord) : Prop :=
  (∀ h j, (w (h + 1)).oscillation j =
    (R : ℝ≥0∞) * (w h).oscillation (R * (j + 1) - 1)) ∧
  ∀ h (t : ℚ) (b : S21.Bit) (left : Bool), 0 < t →
    tangentAt (w (h + 1)) b left t =
      (R : EReal) * tangentAt (w h) b left ((t : ℝ) / R)

/-- Exact probability and observation assumptions for the GENERAL raw-word
version. The source likelihood is L10.4's input, never an S20 tangent assertion.
All bases are interior and come from one deterministic interval of width O(Te^-N). -/
def RawAdmissible {Ω : Type*} [MeasurableSpace Ω]
    (c : ScaleParameters) (E : MainExperiment Ω) : Prop :=
  AdmissibleSequence c E.parameters ∧
  (∀ n, IsProbabilityMeasure (E.original n) ∧ Measurable (E.path n) ∧
    ∀ t, MeasurableSet {ω | t ∈ E.bad n ω}) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ n,
    (∀ ω, E.bad n ω ⊆ E.candidates n) ∧
    (E.candidates n).card ≤ C * Real.exp ((c.exponents.b - 1) * (E.parameters n).N) ∧
    (∀ t ∈ E.candidates n, ∀ u ∈ E.candidates n,
      |((t - u : ℤ) : ℝ)| ≤ C * (E.parameters n).T * Real.exp (-(E.parameters n).N)) ∧
    (∀ t ∈ E.candidates n,
      (E.parameters n).T * Real.exp (-c.exponents.a * (E.parameters n).N) < (t : ℝ) ∧
      (t : ℝ) < (E.parameters n).T *
        (1 - Real.exp (-c.exponents.a * (E.parameters n).N)))) ∧
  (∀ n, ENNReal.ofReal (Real.exp (-c.failureExponent * (E.parameters n).N)) ≤
    E.original n (liftEvent c E n)) ∧
  (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ n,
    (E.original n).map (fun ω => fun i : Fin (F14.segmentBudget (E.parameters n).p) =>
      fun a => E.path n ω (i.val + 1) a - E.path n ω i.val a) ≤
    C • (S08.rawWordLaw S03.cStar S03.f S03.gTilde
      (F14.segmentBudget (E.parameters n).p)).map
      (fun w i a => if (if a = (0 : Fin 2) then (w i).1 = .left else (w i).1 = .right)
        then (w i).2 else 0))

example (X : IntegerPath) (t : ℤ) (r P : ℝ) (j : ℕ) (b : Bool) (a : Fin 2) :
    (observeTangent X t r P).offsets j b a =
      ((((X (t + directionSign b * ⌊windowInner j * r⌋) a - X t a : ℤ) : ℝ) / P : ℝ) : EReal) := rfl
example {Ω : Type*} [MeasurableSpace Ω] (c : ScaleParameters) (E : MainExperiment Ω)
    (n : ℕ) : (liftEvent c E n) =
      {ω | Real.exp (c.exponents.tau * (c.exponents.b - 1) * (E.parameters n).N) <
        ((E.bad n ω).card : ℝ)} := rfl

end CriticalFK.S20
