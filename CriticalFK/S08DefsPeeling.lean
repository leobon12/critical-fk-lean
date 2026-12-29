import CriticalFK.S08DefsLaws
import CriticalFK.S03DefsGluing

/-! The exact target-retaining peeling kernel, including the ring run vector.
Unlike S03's larger-component perimeter kernel, admissibility uses TWO side
lists. The kernel is total; probability and actual-map realization are separate
obligations. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S08
open F14

instance : MeasurableSpace Step := ⊤
instance : DiscreteMeasurableSpace Step := ⟨fun _ => trivial⟩
instance : MeasurableSpace (Option Step) := ⊤
instance : DiscreteMeasurableSpace (Option Step) := ⟨fun _ => trivial⟩

/-- Full marked reference weight; summing run vectors gives (5.1). -/
def markedWeight : Step → ℝ
  | .bridge _ j => S03.cStar⁻¹ ^ 2 * S03.f j
  | .face _ runs => if 0 < runs.length then
      S03.cStar⁻¹ ^ 2 * (1 / 2 : ℝ) ^ (runs.length + runs.sum) * S03.f runs.sum else 0

/-- Unnormalized one-step transition with the exact survivor perimeter. -/
def peelStepMass (b : SideLengths) (a : Step) : ℝ≥0∞ :=
  match lengthStep b a with
  | none => 0
  | some c => ENNReal.ofReal (markedWeight a * S03.f c.perimeter / S03.f b.perimeter)

def peelStepLaw (b : SideLengths) : Measure Step :=
  Measure.sum (fun a => peelStepMass b a • Measure.dirac a)

def peelWordMass : SideLengths → List Step → ℝ≥0∞
  | _, [] => 1
  | b, a :: w => match lengthStep b a with
    | none => 0
    | some c => peelStepMass b a * peelWordMass c w

def peelWordLaw (b : SideLengths) (n : ℕ) : Measure (Fin n → Step) :=
  Measure.sum (fun w => peelWordMass b (List.ofFn w) • Measure.dirac w)

def forgetStep (a : Step) : RawMove := (a.side, a.increment)

def peelingIncrementLaw (b : SideLengths) (n : ℕ) : Measure (Fin n → RawMove) :=
  (peelWordLaw b n).map (fun w i => forgetStep (w i))

def peelingPathLaw (P : ℝ) (b : SideLengths) (h : ℝ≥0) : Measure VectorPath :=
  (peelingIncrementLaw b ⌊F05.peelingTime P * (h : ℝ)⌋₊).map
    (scaledWordPath P ((b.left : ℝ) / P, (b.right : ℝ) / P))

/-- Actual S03 disk payload, together with its perimeter. -/
abbrev Filling := Σ p : ℕ, S03.Disk p
instance : MeasurableSpace Filling := ⊤
instance : DiscreteMeasurableSpace Filling := ⟨fun _ => trivial⟩
instance : MeasurableSpace (Option Filling) := ⊤
instance : DiscreteMeasurableSpace (Option Filling) := ⟨fun _ => trivial⟩

/-- Children contain every zero-perimeter disk and the final survivor. -/
def childPerimeters : SideLengths → List Step → List ℕ
  | b, [] => [b.perimeter]
  | b, a :: w => a.child :: match lengthStep b a with
      | none => []
      | some c => childPerimeters c w

def fillingsLaw (ps : List ℕ) : Measure (Fin ps.length → Filling) :=
  (Measure.pi (fun i : Fin ps.length => S03.criticalDisk (ps.get i))).map
    (fun d i => ⟨ps.get i, d i⟩)

/-- Exposed length/mark information. No filling is present in this sigma field. -/
def skeletonSigma {n : ℕ} (b : SideLengths) :
    MeasurableSpace (Σ w : Fin n → Step, Fin (childPerimeters b (List.ofFn w)).length → Filling) :=
  MeasurableSpace.comap Sigma.fst inferInstance

/-- A finite local record. Whole paths are reconstructed from all finite
restrictions, not by claiming convergence of their terminal durations. -/
structure FiniteExploration where
  initial : SideLengths
  word : List Step
  payload : ℕ → Option Filling

instance : MeasurableSpace FiniteExploration :=
  MeasurableSpace.comap (fun r => (r.initial.left, r.initial.right, r.word, r.payload)) inferInstance

def finiteExplorationLaw (b : SideLengths) (n : ℕ) : Measure FiniteExploration :=
  (peelWordLaw b n).bind fun w =>
    (fillingsLaw (childPerimeters b (List.ofFn w))).map fun d =>
      ⟨b, List.ofFn w, fun i => if h : i < (childPerimeters b (List.ofFn w)).length
        then some (d ⟨i, h⟩) else none⟩

/-- A one-bit orientation per physical loop, sampled before any route. The
loop IDs are exposed once, and compatible routes consult the same function. -/
def orientations (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi (fun _ => (1 / 2 : ℝ≥0∞) • Measure.dirac false +
    (1 / 2 : ℝ≥0∞) • Measure.dirac true)

/-- Raw vertex carriers reuse ST1 connected components, with one vertex at p=0. -/
def FillingVertex : Filling → Type
  | ⟨_, .inl _⟩ => Unit
  | ⟨_, .inr T⟩ => ST1.Vertex (ST1.representative T.2.val).1.val

def IntrinsicBoundary (D : Filling) (v : FillingVertex D) : Prop :=
  match D with
  | ⟨_, .inl _⟩ => True
  | ⟨_, .inr T⟩ => ∃ i a, S03.boundaryDart (.inr T) i = some a ∧
      (ST1.vertexGraph (ST1.representative T.2.val).1.val).connectedComponentMk a = v

/-- General inverse-assembly interface, used when no S03 bridge/face map
bijection is published. These are data, with no injectivity or law assumptions. -/
structure Assembly (p : ℕ) (n : ℕ) (ps : Fin n → ℕ) where
  parent : (∀ i, S03.Disk (ps i)) → S03.Disk p
  event : Set (S03.Disk p)
  exposedTriangles : ℕ
  loopMultiplicity : ℝ≥0∞

def Assembly.Exact {p n : ℕ} {ps : Fin n → ℕ} (a : Assembly p n ps) : Prop :=
  Function.Injective a.parent ∧ Set.range a.parent = a.event ∧
  ∀ ds, S03.diskWeight S03.X (a.parent ds) =
    a.loopMultiplicity * ENNReal.ofReal S03.X ^ a.exposedTriangles *
      ∏ i, S03.diskWeight S03.X (ds i)

example : childPerimeters ⟨2, 0⟩ [.bridge .left 0] = [0, 2] := by decide
example (b : SideLengths) : peelWordMass b [] = 1 := rfl
example (b : SideLengths) : forgetStep (.face .left [0, 0]) = (.left, 0) := by decide
example : FillingVertex ⟨0, S03.pointDisk⟩ = Unit := rfl
example : IntrinsicBoundary ⟨0, S03.pointDisk⟩ () := trivial
example (p n : ℕ) (ps : Fin n → ℕ) (d : S03.Disk p) :
    (Assembly.mk (fun _ => d) {d} 0 1 : Assembly p n ps).exposedTriangles = 0 := rfl

end CriticalFK.S08
