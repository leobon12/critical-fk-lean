import CriticalFK.S15DefsPrototype
import CriticalFK.S01DefsCylinder
import CriticalFK.S10DefsField
import CriticalFK.S14DefsFields
import IGBlueprint.Lib.N21_2FinModA
import Mathlib.Probability.Distributions.Gaussian.Real

/-! An explicit full-height cylinder representative for the owned prototype.
All fields, cylinder operations, and the single global period are imported from
S01/S10. No Gaussian-equivalence assertion is built into this probability model. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S15

abbrev GaugeSample := (((S01.ShapeSample × ℝ) × ℝ) × ℂ) × S10.AuxiliaryField
abbrev LocalPair (U : Window) := Fld U × S10.LocalAuxiliaryField U

def planarGauge : Measure ℂ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p => (p.1 : ℂ) + p.2 * Complex.I)

def gaugeLaw : Measure GaugeSample :=
  (((S01.shapeLaw.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)).prod planarGauge).prod
    S10.auxiliaryLaw

def gaugeEnd (ω : GaugeSample) : ℂ := ω.1.2

/-- The critical cylinder shape in the coordinate of ℂ, as a distribution on the whole plane; the radial part is locally
integrable at 0 almost surely. Its restriction to the punctured plane is `S01.cylinderShape 0`. -/
def planeShape (ω : S01.ShapeSample) : PlaneField :=
  ω.2.2 - regular ⊤ (fun z => S01.radialDeficit 0 ω (Real.log ‖z‖))

/-- Translation, height, charge two, finite end; written with charts of ℂ onto ℂ. -/
def gaugeField (ω : GaugeSample) : PlaneField :=
  MoT.S03F1.comp ⊤ (fun z => z - gaugeEnd ω)
    (shift (MoT.S03F1.comp ⊤ (fun z => (Real.exp (-ω.1.1.1.2) : ℂ) * z) (planeShape ω.1.1.1.1)) ω.1.1.2 -
      regular ⊤ (fun z => 2 * Real.log ‖z‖))

def gaugePair (U : Window) (ω : GaugeSample) : LocalPair U :=
  (restrictField U (gaugeField ω), S10.localField U ω.2)

def exteriorGauge (R : ℝ) : Measure GaugeSample :=
  weightedPrototype gaugeLaw (fun ω => if R < ‖gaugeEnd ω‖ then 1 else 0)

def prototypePairLaw (U : Window) (R : ℝ) : Measure (LocalPair U) :=
  (exteriorGauge R).map (gaugePair U)

/-- Ordinary pinned GFF plus an independent nondegenerate actual height. -/
def ordinaryHeightLaw (U : Window) (ρ : Test U) : Measure (Fld U) :=
  ((S01.pinnedReference U ρ).prod (gaussianReal 0 1)).map (fun p => shift p.1 p.2)

def ordinaryPairLaw (U : Window) (ρ : Test U) : Measure (LocalPair U) :=
  (ordinaryHeightLaw U ρ).prod (S10.auxiliaryLaw.map (S10.localField U))

/-- The charge term is TWO; J has scalar pullback and no charge. -/
def zoomPair (U : Window) (z : ℂ) (r τ : ℝ)
    (h : PlaneField) (J : S10.AuxiliaryField) : LocalPair U :=
  (shift (MoT.S03F1.comp U (fun w => z + r * w) h) (2 * Real.log r + τ),
    S10.scalarPullback ⊤ U (fun w => z + r * w) (S10.localField ⊤ J))

/-- A countable grid code; no source is reused at a different geometric shell. -/
abbrev GridCode := ℕ × ℤ × ℤ × ℤ

def gridShell (g : ShellGeometry) (c : GridCode) : Shell :=
  let r : ℝ := (g.base : ℝ) ^ (-(c.1 : ℤ))
  ⟨g.gridMesh * r * ((c.2.1 : ℂ) + (c.2.2.1 : ℂ) * Complex.I), r, c.2.2.2, c.1⟩

def inAncestry (g : ShellGeometry) (x : ℂ) (s : Shell) : Prop :=
  |(x - s.center).re| ≤ g.gridMesh * s.radius / 2 ∧
  |(x - s.center).im| ≤ g.gridMesh * s.radius / 2

/-- Actual output slots are represented by independent private uniforms. The
candidate index is the SAME upstream vector tag for all labels. -/
def shellSeedLaw : Measure (GridCode → ℕ → ℝ) :=
  Measure.infinitePi (fun _ => Measure.infinitePi (fun _ : ℕ => S10.phaseLaw))

example (U : Window) (z : ℂ) (h : PlaneField) (J : S10.AuxiliaryField) :
    (zoomPair U z 1 0 h J).1 = MoT.S03F1.comp U (fun w => z + w) h := by
  simp [zoomPair, IGBlueprint.Lib.N21_2Fin.shift_zero]
example (g : ShellGeometry) (i j k : ℤ) : (gridShell g (0,i,j,k)).radius = 1 := by
  simp [gridShell]
end CriticalFK.S15
