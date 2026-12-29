import MoT.Anc3Def
import CriticalFK.S01DefsLocal
import Mathlib.Probability.Distributions.Gamma

/-! S04, pp. 34–39. Fields and their evaluation sigma algebras, ordinary
weight-two disks, Bessel paths, and radius-normalized chaos are MoT objects.
All new laws are measures; their probability/finite-mass properties are
separate statements. The compactified strip is represented by the closed
unit disk in ℂ, via exp followed by the displayed Cayley map. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.S04

abbrev StripField := Fld quantumStrip
abbrev DiskField := Fld dWin
abbrev StripNoise := TwoSided × HField

/-- The strict parameter range of Section 4. -/
def Subcritical (γ : ℝ) : Prop := Real.sqrt (8 / 3) < γ ∧ γ < 2

def gap (γ : ℝ) : ℝ := 2 - γ
def drift (γ : ℝ) : ℝ := Q γ - γ
def shape (γ : ℝ) : ℝ := 4 / γ ^ 2
def exponent (γ : ℝ) : ℝ := 2 * drift γ / γ

/-- Standard upper half-plane to disk map; 0 and ∞ give -1 and 1. -/
def cayley (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)
def uncayley (z : ℂ) : ℂ := Complex.I * (1 + z) / (1 - z)
def compactify (z : ℂ) : ℂ := cayley (Complex.exp z)
def stripBoundary (x : ℝ) : ℂ :=
  (Real.log |x| : ℂ) + if x < 0 then (Real.pi : ℂ) * Complex.I else 0

/-- Existing ordinary disk, weight 2, raw perimeter ℓ. -/
def ordinaryDiskH (γ ℓ : ℝ) : Measure HField := diskAt γ 2 ℓ

def ordinaryDiskStrip (γ ℓ : ℝ) : Measure StripField :=
  (ordinaryDiskH γ ℓ).map (chg γ quantumStrip Complex.exp)

def ordinaryDiskUnitChart (γ ℓ : ℝ) : Measure DiskField :=
  (ordinaryDiskH γ ℓ).map (chg γ dWin uncayley)

/-- Flat strip area in the units μγ/[2(2-γ)], only used for γ<2. -/
abbrev stripAreaBelow : ℝ → StripField → Measure ℂ := fun γ h => CriticalFK.S01.normalizedChaos γ h

/-- Both boundary occurrences, transported from the two real rays. -/
def stripRawBoundary (γ : ℝ) (h : StripField) : Measure ℂ :=
  (qLen γ (chg γ hWin Complex.log h)).map stripBoundary

/-- Initial boundary units νγ/(2-γ), before the deterministic conversion. -/
def stripBoundaryBelow (γ : ℝ) (h : StripField) : Measure ℂ :=
  (ENNReal.ofReal (gap γ))⁻¹ • stripRawBoundary γ h

/-- The common, untilted Brownian/lateral-GFF coupling. -/
def stripNoiseLaw : Measure StripNoise := fieldSample hWin latH

/-- Minus `hat 2 a`: the two independent variance-two radial deficits. -/
def radialDeficit (a : ℝ) (w : TwoSided) (t : ℝ) : ℝ := -hat 2 a w t

def stripShape (γ : ℝ) (ω : StripNoise) : StripField :=
  S03F1.comp quantumStrip Complex.exp ω.2 +
    regular quantumStrip (fun z => hat 2 (drift γ) ω.1 z.re)

def initialPerimeter (γ : ℝ) (ω : StripNoise) : ℝ≥0∞ :=
  stripBoundaryBelow γ (stripShape γ ω) univ

def perimeterPower (γ : ℝ) (ω : StripNoise) : ℝ≥0∞ :=
  initialPerimeter γ ω ^ exponent γ

def perimeterMoment (γ : ℝ) : ℝ≥0∞ := ∫⁻ ω, perimeterPower γ ω ∂stripNoiseLaw

def diskTilt (γ : ℝ) : Measure StripNoise :=
  stripNoiseLaw.withDensity (fun ω => perimeterPower γ ω / perimeterMoment γ)

def perimeterShift (γ ℓ : ℝ) (V : ℝ≥0∞) : ℝ :=
  (2 / γ) * Real.log (ℓ / V.toReal)

def initialDiskField (γ ℓ : ℝ) (ω : StripNoise) : StripField :=
  shift (stripShape γ ω) (perimeterShift γ ℓ (initialPerimeter γ ω))

def initialDiskLaw (γ ℓ : ℝ) : Measure StripField :=
  (diskTilt γ).map (initialDiskField γ ℓ)

/-- Inverse-Gamma density, including the indicator of positive area. -/
def areaDensity (r s v : ℝ) : ℝ≥0∞ :=
  if 0 < v then ENNReal.ofReal
    (s ^ (2 * r) / Real.Gamma r * v ^ (-1 - r) * Real.exp (-(s ^ 2) / v)) else 0

def diskAreaLaw (r s : ℝ) : Measure ℝ := volume.withDensity (areaDensity r s)

def initialAreaLaw (γ ℓ : ℝ) : Measure ℝ :=
  (ordinaryDiskStrip γ (gap γ * ℓ)).map (fun h => (stripAreaBelow γ h univ).toReal)

/-- The conversion is selected by the paper's area-law normalization.
The existence/uniqueness of this positive number is U4.1-units. -/
def BoundaryScaleSpec (γ b : ℝ) : Prop :=
  0 < b ∧ ∀ ℓ : ℝ, 0 < ℓ → initialAreaLaw γ ℓ = diskAreaLaw (shape γ) (b * ℓ)

def boundaryScaleBelow (γ : ℝ) : ℝ :=
  if h : ∃ b, BoundaryScaleSpec γ b then h.choose else 1

/-- A real limit is total even before its existence is proved. -/
def boundaryScaleCritical : ℝ := limUnder (𝓝[<] (2 : ℝ)) boundaryScaleBelow

def boundaryScale (γ : ℝ) : ℝ :=
  if γ = 2 then boundaryScaleCritical else boundaryScaleBelow γ

example : cayley 0 = -1 := by norm_num [cayley]
example : gap 2 = 0 := by norm_num [gap]
example : shape 2 = 1 := by norm_num [shape]
example (r s : ℝ) : areaDensity r s 0 = 0 := by simp [areaDensity]
example : IsProbabilityMeasure stripNoiseLaw := by unfold stripNoiseLaw; infer_instance
example (a : ℝ) (w : TwoSided) (t : ℝ) : 0 ≤ radialDeficit a w t := by
  exact neg_nonneg.mpr (hat_nonpos 2 a w t)
example (γ : ℝ) : ordinaryDiskH γ 1 = diskAt γ 2 1 := rfl

end CriticalFK.S04
