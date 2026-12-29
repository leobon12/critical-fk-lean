import CriticalFK.S08DefsChain

noncomputable section
open MeasureTheory Set IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.S08

/-- The lateral boundary length must use the SAME translated loop as the
actual seam. Its stationary law is a theorem; it is not constant in t on a
fixed lateral-field sample. At t=0 this is the previously defined length. -/
def lateralLengthAt (γ t : ℝ) (ω : S01.ShapeSample) (a : ChainShape) : ℝ :=
  (S04.stripLength γ (MoT.chg γ quantumStrip
    (fun z => (Real.exp t : ℂ) * openExtension a.1 (S04.compactify z))
    (S01.chargedCylinder (ST2.QGamma γ) (S01.lateralField ω))) univ).toReal

example (γ : ℝ) (ω : S01.ShapeSample) (a : ChainShape) :
    lateralLengthAt γ 0 ω a = lateralLength γ ω a := by
  simp [lateralLengthAt, lateralLength]

end CriticalFK.S08
