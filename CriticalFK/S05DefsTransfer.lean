import CriticalFK.S05DefsStrip

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

def smoothBump (x : ℝ) : ℝ :=
  if x ∈ Ioo 0 1 then Real.exp (-1 / (x * (1 - x))) else 0

def tailKernel (v y : ℝ) : ℝ :=
  if 0 < v then v / (∫ x, smoothBump x) * smoothBump (v * (y - v) + 2) else 0

def transverseAverage (h : S04.StripField) (y : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ =>
    (Real.pi)⁻¹ * ∫ a in Ioo (1 / ((n : ℝ) + 1)) (Real.pi - 1 / ((n : ℝ) + 1)),
      quantumCircle h ((y : ℂ) + (a : ℂ) * Complex.I) (1 / (2 * ((n : ℝ) + 1)))

def smoothedTail (γ : ℝ) (p : Lift × Geometry) (t : ℝ≥0) (v : ℝ) : ℝ :=
  ∫ y, transverseAverage (remainingStrip γ (liftField p.1) p.2 t) y * tailKernel v y

def splitOfField (γ : ℝ) (h : S04.StripField) : Split :=
  let d := S04.diskState γ h
  let x := (S04.arcMeasure d.2.2 (-1) 1 univ).toReal
  (x, (d.2.2 univ).toReal - x)

/-- Compensation uses both signs on each individual side, in the fixed
strictly stable convention. -/
def cutsChange (γ : ℝ) (C : CutConfiguration) (i : Bool) (t : ℝ≥0) : ℝ :=
  limUnder atTop fun n : ℕ =>
    (∫ a in {a : CutAtom | a.1 ≤ t ∧ a.2.1 = i ∧ (1 / 2 : ℝ) ^ n < a.2.2.2.1},
      (if a.2.2.1 then a.2.2.2.1 else -a.2.2.2.1) ∂C) -
    (t : ℝ) * ((jumpCoefficient γ true - jumpCoefficient γ false) /
      (index γ - 1) * ((1 / 2 : ℝ) ^ n) ^ (1 - index γ))

def outputIncrements (γ : ℝ) (o : StripOutput) (s : ℝ≥0) : Split :=
  (cutsChange γ o.1 false s, cutsChange γ o.1 true s)

def backtracked (γ : ℝ) (t : ℝ≥0) (o : StripOutput) (s : ℝ≥0) : Split :=
  splitOfField γ o.2 - outputIncrements γ o t + outputIncrements γ o s

def validOutput (γ : ℝ) (t : ℝ≥0) : Set StripOutput :=
  {o | ∀ s ∈ Icc 0 t, backtracked γ t o s ∈ positiveSplits}

abbrev LengthProjection := Split × (ℝ≥0 → Split)

def outputProjection (γ : ℝ) (t : ℝ≥0) (o : StripOutput) : LengthProjection :=
  (backtracked γ t o 0, fun s => outputIncrements γ o (min s t))

def referenceProjection (γ : ℝ) (t : ℝ≥0) : Measure LengthProjection :=
  (((volume : Measure Split).prod (stableLaw γ)).withDensity
    (fun p => if positiveThrough p.1 t p.2 then
      ENNReal.ofReal (diskConstant γ * total (p.1 + p.2.val t) ^ (-1 - index γ))
      else 0)).map (fun p => (p.1, stoppedPath p.2 t))

def validProductOutput (γ : ℝ) (t : ℝ≥0) : Measure StripOutput :=
  (productOutputMeasure γ t).restrict (validOutput γ t)

/-- One finite mass partition of the projected law, before taking any limit.
Both starting and terminal split are bounded away from the axes. -/
def projectionWindow (t : ℝ≥0) (n : ℕ) : Set LengthProjection :=
  {p | ∀ i, sideValue p.1 i ∈ Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ∧
    sideValue (p.1 + p.2 t) i ∈ Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)}

def fieldGauge (h : S04.StripField) : ℝ :=
  sInf {u | transverseAverage h u = sSup (range (transverseAverage h))}

def outputGaugeWindow : Set StripOutput := {o | fieldGauge o.2 ∈ Ico 0 1}

def gaugedDiskOutput (γ : ℝ) (t : ℝ≥0) : Measure StripOutput :=
  (diskOutputMeasure γ t).restrict outputGaugeWindow

def gaugedValidProduct (γ : ℝ) (t : ℝ≥0) : Measure StripOutput :=
  (productOutputMeasure γ t).restrict (outputGaugeWindow ∩ validOutput γ t)

example : tailKernel 0 = fun _ => 0 := by funext y; simp [tailKernel]
example (γ : ℝ) (t : ℝ≥0) (o : StripOutput) :
    backtracked γ t o t = splitOfField γ o.2 := by simp [backtracked]

end CriticalFK.S05
