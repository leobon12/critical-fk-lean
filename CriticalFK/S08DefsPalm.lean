import CriticalFK.ST2Law
import CriticalFK.ST3CLE
import CriticalFK.S04Defs
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.Prod

/-! Counting Palm measures, pp.66–71. No probability normalization of an
infinite loop collection is made. The owner definitions of sphere, loops,
area and disk area density are imported unchanged. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S08

abbrev PalmPoint := ST2.State × ST3.Loop × Bool

/-- Counting retains every occurrence at every nesting depth. -/
def loopCounting (Γ : ST3.LoopCollection) : Measure ST3.Loop :=
  Measure.sum (fun i : ST3.Occurrence Γ => Measure.dirac (ST3.occurrenceLoop i))

def fairSide : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false +
  (1 / 2 : ℝ≥0∞) • Measure.dirac true

/-- Campbell measure on a sphere state, a counted loop, and a fair side. -/
def loopPalm (P : Measure ST2.State) (ν : Measure ST3.LoopCollection) : Measure PalmPoint :=
  (P.prod ν).bind (fun x => ((loopCounting x.2).prod fairSide).map
    (fun y => (x.1, y.1, y.2)))

def criticalLoopPalm : Measure PalmPoint :=
  loopPalm (ST2.Pcrit : Measure ST2.State) (ST3.cle4Law : Measure ST3.LoopCollection)

/-- False is the bounded side in the fixed plane chart. The independent fair
bit removes this auxiliary choice. Trace points belong to neither open side. -/
def sideDomain (η : ST3.Loop) (side : Bool) : Set ST3.Sphere :=
  if side then connectedComponentIn η.traceᶜ (OnePoint.infty : ST3.Sphere)
  else ST3.loopInterior η

def sideArea (x : PalmPoint) : ℝ :=
  ((x.1.2 : Measure ST3.Sphere) (sideDomain x.2.1 x.2.2)).toReal

def separationWeight (v : ℝ) : ℝ≥0∞ := ENNReal.ofReal (2 * v * (1 - v))

def separatedPalm (μ : Measure PalmPoint) : Measure PalmPoint :=
  μ.withDensity (fun x => separationWeight (sideArea x))

/-- Positive densities, not a Dirac choice of the total area. -/
def PositiveScaleDensity (w : ℝ → ℝ≥0∞) : Prop :=
  Measurable w ∧ (∀ᵐ A ∂volume.restrict (Ioi (0 : ℝ)), 0 < w A ∧ w A < ⊤) ∧
  SigmaFinite ((volume.restrict (Ioi (0 : ℝ))).withDensity w)

/-- Uniform phase in relative quantum length, represented by [0,1). -/
def phaseLaw : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

/-- All-loop density. `r=1` and `C=1/(2π²)` gives the printed constant. -/
def palmDensity (r C : ℝ) (sv : ℝ × ℝ) : ℝ≥0∞ :=
  if 0 < sv.1 ∧ 0 < sv.2 ∧ sv.2 < 1 then
    ENNReal.ofReal (C * sv.1 ^ (-2 * r - 3)) *
      S04.areaDensity r sv.1 sv.2 * S04.areaDensity r sv.1 (1 - sv.2)
  else 0

def palmParameterLaw (r C : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (palmDensity r C)

def separatedParameterLaw (r C : ℝ) : Measure (ℝ × ℝ) :=
  (palmParameterLaw r C).withDensity (fun sv => separationWeight sv.2)

def criticalPalmConstant : ℝ := 1 / (2 * Real.pi ^ 2)

def normalizedPalmConstant (r I : ℝ) : ℝ := r * Real.Gamma r * I / 2

/-- A regular conditional area kernel is constrained only almost everywhere.
No continuity in the null-conditioned area parameter is built in. -/
def IsAreaDisintegration {D : Type*} [MeasurableSpace D]
    (Q : Measure D) (area : D → ℝ) (aLaw : Measure ℝ)
    (K : ℝ → Measure D) : Prop :=
  Measurable K ∧ Q.map area = aLaw ∧ Q = aLaw.bind K ∧
  ∀ᵐ v ∂aLaw, IsProbabilityMeasure (K v) ∧
    ∀ᵐ d ∂K v, area d = v

/-- Total choice; its existence and version invariance are separate statements. -/
def areaKernel {D : Type*} [MeasurableSpace D]
    (Q : Measure D) (area : D → ℝ) (aLaw : Measure ℝ) : ℝ → Measure D :=
  if h : ∃ K, IsAreaDisintegration Q area aLaw K then h.choose else fun _ => 0

/-- Abstract matched surfaces keep s,v, both fields and the relative phase. -/
abbrev MatchedPair (D : Type*) := (ℝ × ℝ) × (D × D) × ℝ

def matchedPairLaw {D : Type*} [MeasurableSpace D]
    (r C : ℝ) (K : ℝ → ℝ → Measure D) : Measure (MatchedPair D) :=
  (palmParameterLaw r C).bind (fun sv =>
    (((K sv.1 sv.2).prod (K sv.1 (1 - sv.2))).prod phaseLaw).map
      (fun d => (sv, d.1, d.2)))

def separatedPairLaw {D : Type*} [MeasurableSpace D]
    (r C : ℝ) (K : ℝ → ℝ → Measure D) : Measure (MatchedPair D) :=
  (matchedPairLaw r C K).withDensity (fun x => separationWeight x.1.2)

/-- Homogeneous disintegration: the factor 1/2 is the common-perimeter to
area Jacobian. Separation gives the additional 2 A₁ A₂/(A₁+A₂)². -/
def unitPairWeight (r C A₁ A₂ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((C / 2) * (A₁ + A₂) ^ (r + 1) *
    (2 * A₁ * A₂ / (A₁ + A₂) ^ 2))

def pairWindow {D : Type*} (c C ε : ℝ) : Set (MatchedPair D) :=
  {x | c ≤ x.1.1 ∧ x.1.1 ≤ C ∧ ε ≤ x.1.2 ∧ x.1.2 ≤ 1 - ε}

/-- Scaling takes an arbitrary supplied measurable surface scaling map.
This is integration of a specified law, not an unspecified 'arbitrary area'. -/
def scaleMixture {D : Type*} [MeasurableSpace D] (w : ℝ → ℝ≥0∞)
    (scale : ℝ → D → D) (μ : Measure D) : Measure D :=
  ((volume.restrict (Ioi (0 : ℝ))).withDensity w).bind
    (fun A => μ.map (scale A))

example : fairSide Set.univ = 1 := by
  simpa [fairSide] using ENNReal.add_halves (1 : ℝ≥0∞)
example : phaseLaw Set.univ = 1 := by simp [phaseLaw]
example (r C v : ℝ) : palmDensity r C (0, v) = 0 := by simp [palmDensity]
example : separationWeight (1 / 2) = (1 / 2 : ℝ≥0∞) := by
  norm_num [separationWeight, ENNReal.ofReal_div_of_pos]
example {D : Type*} [MeasurableSpace D] (area : D → ℝ) (Q : Measure D) (a : Measure ℝ)
    (h : ¬ ∃ K, IsAreaDisintegration Q area a K) : areaKernel Q area a = fun _ => 0 := by
  simp [areaKernel, h]

end CriticalFK.S08
