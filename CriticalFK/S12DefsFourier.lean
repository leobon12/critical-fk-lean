import CriticalFK.S12DefsBridges

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S12

/-- E5.1 characteristic function, with exp(i θ·x), not exp(2πi θ·x). -/
def rawCharacteristic (θ : ℝ × ℝ) : ℂ :=
  ∫ a, Complex.exp (Complex.I *
    ((θ.1 * (S08.rawVector a).1 + θ.2 * (S08.rawVector a).2 : ℝ) : ℂ))
    ∂S08.rawMoveLaw S03.cStar S03.f S03.gTilde

def torusFrequency (θ : ℝ × ℝ) : Prop :=
  |θ.1| ≤ Real.pi ∧ |θ.2| ≤ Real.pi

def bridgeEndOscillation (ε δ : ℝ) (z : ℝ × ℝ) (w : SidePath) : Prop :=
  (∃ u : ℝ≥0, (u : ℝ) ≤ δ ∧ ε < ‖S08.vectorEval w u‖) ∨
  ∃ u : ℝ≥0, 1 - δ ≤ (u : ℝ) ∧ (u : ℝ) ≤ 1 ∧ ε < ‖S08.vectorEval w u - z‖

example : torusFrequency (0, 0) := by simp [torusFrequency, Real.pi_pos.le]

end CriticalFK.S12
