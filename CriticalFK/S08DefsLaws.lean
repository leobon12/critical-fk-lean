import CriticalFK.S08DefsSlots
import CriticalFK.F05PathDefs
import CriticalFK.F14Measurable
import CriticalFK.S03DefsUnits
import CriticalFK.S07DefsCauchy
import Mathlib.MeasureTheory.Measure.Prod

/-! Raw marked words and their finite restrictions, pp.72–73. Kernels are
measures until normalization is proved. All discrete alphabets carry the full
sigma algebra. Path laws use vector (not coordinatewise) local J1. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S08
open CriticalFK.F14

instance : MeasurableSpace Side := ⊤
instance : DiscreteMeasurableSpace Side := ⟨fun _ => trivial⟩

/-- Retains the side even for the degree-two zero face step. -/
instance : MeasurableSpace (List ℕ) := ⊤
instance : DiscreteMeasurableSpace (List ℕ) := ⟨fun _ => trivial⟩

abbrev RawMove := Side × ℤ
abbrev VectorPath := GMCTilings.CadlagPath 2

/-- The missing S03 perimeter sequences are arguments, not new definitions. -/
def sideWeight (c : ℝ) (f g : ℕ → ℝ) (d : ℤ) : ℝ :=
  if d ≤ -2 then c⁻¹ ^ 2 * f (-d - 2).toNat
  else c⁻¹ ^ 2 * g (d + 2).toNat / 2

def moveWeight (c : ℝ) (f g : ℕ → ℝ) (a : RawMove) : ℝ := sideWeight c f g a.2

def rawMoveLaw (c : ℝ) (f g : ℕ → ℝ) : Measure RawMove :=
  Measure.sum (fun a => ENNReal.ofReal (moveWeight c f g a) • Measure.dirac a)

def rawWordLaw (c : ℝ) (f g : ℕ → ℝ) (n : ℕ) : Measure (Fin n → RawMove) :=
  Measure.pi (fun _ => rawMoveLaw c f g)

def rawVector (a : RawMove) : ℝ × ℝ :=
  match a.1 with | .left => (a.2, 0) | .right => (0, a.2)

/-- Canonical representative only for updating lengths; run marks are sampled
separately and are not lost from actual ring observations. -/
def moveStep (a : RawMove) : Step :=
  if a.2 ≤ -2 then .bridge a.1 (-a.2 - 2).toNat
  else .face a.1 (List.replicate (a.2 + 2).toNat 0)

def wordEndpoint {n : ℕ} (b : SideLengths) (w : Fin n → RawMove) : Option SideLengths :=
  runLengths b ((List.ofFn w).map moveStep)

def wordLikelihood {n : ℕ} (f : ℕ → ℝ) (b : SideLengths) (w : Fin n → RawMove) : ℝ≥0∞ :=
  match wordEndpoint b w with
  | none => 0
  | some e => ENNReal.ofReal (f e.perimeter / f b.perimeter)

/-- The reference finite measure. Identification with actual exploration is E5.1. -/
def weightedWordLaw (c : ℝ) (f g : ℕ → ℝ) (b : SideLengths) (n : ℕ) :
    Measure (Fin n → RawMove) := (rawWordLaw c f g n).withDensity (wordLikelihood f b)

def wordVector {n : ℕ} (w : Fin n → RawMove) (j : ℕ) : ℝ × ℝ :=
  ∑ i : Fin n, if i.val < j then rawVector (w i) else 0

/-- The F05 clock is reused verbatim. Prefixes extend constantly after n steps. -/
def scaledWordPath {n : ℕ} (P : ℝ) (z : ℝ × ℝ) (w : Fin n → RawMove) : VectorPath :=
  GMCTilings.stepPath (Real.toNNReal (1 / F05.peelingTime P))
    (fun j => WithLp.toLp 2 ![z.1 + (wordVector w j).1 / P,
      z.2 + (wordVector w j).2 / P])

/-- No raw Cauchy process is redefined: this is only a change of path carrier.
Fallback is the zero step path; its irrelevance is a separate obligation. -/
def vectorVersion (w : S07.RawPath) : VectorPath :=
  if h : ∃ p : VectorPath, ∀ t, p t 0 = (w.val t).1 ∧ p t 1 = (w.val t).2
  then h.choose else GMCTilings.stepPath 1 (fun _ => 0)

def rawVectorLaw : Measure VectorPath := S07.rawCauchyLaw.map vectorVersion

def vectorEval (w : VectorPath) (t : ℝ≥0) : ℝ × ℝ := (w t 0, w t 1)

def vectorLeft (w : VectorPath) (t : ℝ≥0) : ℝ × ℝ :=
  (Function.leftLim (fun s => w s 0) t, Function.leftLim (fun s => w s 1) t)

def CompactSurvival (h : ℝ≥0) (δ M : ℝ) (w : VectorPath) : Prop :=
  ∀ t ≤ h, ∀ i : Fin 2,
    δ ≤ w t i ∧ w t i ≤ M ∧
    (0 < t → δ ≤ Function.leftLim (fun s => w s i) t ∧
      Function.leftLim (fun s => w s i) t ≤ M)

/-- The event is a Borel continuity set; zero-mass restrictions are allowed. -/
def SurvivalTest (ν : Measure VectorPath) (h : ℝ≥0) (δ M : ℝ)
    (A : Set VectorPath) : Prop :=
  0 < h ∧ 0 < δ ∧ δ < M ∧ MeasurableSet A ∧
  A ⊆ {w | CompactSurvival h δ M w} ∧ ν (frontier A) = 0

/-- Compact-start convergence is quantified sequentially, hence includes
all positive starts rather than an almost-everywhere disintegration. -/
def ConvergingStarts (P : ℕ → ℝ) (b : ℕ → SideLengths) (z : ℝ × ℝ) : Prop :=
  (∀ n, 1 < P n) ∧ Tendsto P atTop atTop ∧ 0 < z.1 ∧ 0 < z.2 ∧
  Tendsto (fun n => (b n).left / P n) atTop (𝓝 z.1) ∧
  Tendsto (fun n => (b n).right / P n) atTop (𝓝 z.2)

/-- Partial sums, including both endpoints, control every cyclic aperture. -/
def RingDiscrepancy (runs : List ℕ) (ε : ℝ) : Prop :=
  ∃ i ≤ runs.length,
    |((runs.take i).sum : ℝ) / runs.length - (i : ℝ) / runs.length| > ε

def ringMass (f : ℕ → ℝ) (k : ℕ) (runs : List ℕ) : ℝ≥0∞ :=
  if runs.length = k then
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + runs.sum) * f runs.sum) else 0

def ringLaw (f : ℕ → ℝ) (k : ℕ) : Measure (List ℕ) :=
  let μ := Measure.sum (fun runs => ringMass f k runs • Measure.dirac runs)
  (μ univ)⁻¹ • μ

def fixedRingLaw (k l : ℕ) : Measure (List ℕ) :=
  let μ := Measure.sum (fun runs : List ℕ =>
    if runs.length = k ∧ runs.sum = l then Measure.dirac runs else 0)
  (μ univ)⁻¹ • μ

/-- The independent geometric count has mass 2^(-k-l) at each run vector. -/
def geometricComposition (k : ℕ) (runs : List ℕ) : ℝ :=
  if runs.length = k then (1 / 2 : ℝ) ^ (k + runs.sum) else 0

example : rawVector (.left, 0) = rawVector (.right, 0) := by simp [rawVector]
example : (Side.left, (0 : ℤ)) ≠ (.right, 0) := by decide
example : moveStep (.right, 0) = .face .right [0, 0] := by decide
example (c : ℝ) (f g : ℕ → ℝ) : sideWeight c f g (-2) = c⁻¹ ^ 2 * f 0 := rfl
example : geometricComposition 1 [0] = (1 / 2 : ℝ) := by norm_num [geometricComposition]
example (f : ℕ → ℝ) (b : SideLengths) :
    wordEndpoint b (fun i : Fin 0 => Fin.elim0 i) = some b := rfl

end CriticalFK.S08
