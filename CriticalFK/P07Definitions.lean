import IGBlueprint.Fields
import Mathlib.MeasureTheory.Constructions.Pi

/-! Definitions for (6.3), paper p. 97. All fields are distributions, equipped
with the test-evaluation sigma algebra of `LQGMetric.DistOn`. -/

noncomputable section
open MeasureTheory IGBlueprint

namespace CriticalFK.P07

/-- The infinite strip of height π, with Dirichlet boundary conditions in
`stripLaw`. -/
def strip : Window :=
  ⟨{z | 0 < z.im ∧ z.im < Real.pi},
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)⟩

/-- The open band of width `w` with left endpoint `a`. Any collar enlargement
used in the application is included in this fixed width. -/
def band (w a : ℝ) : Window :=
  strip ⊓ ⟨{z | a < z.re ∧ z.re < a + w},
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)⟩

/-- The centered zero-Dirichlet GFF, in logarithmic covariance normalization. -/
def stripLaw : Measure (Fld strip) := gffLaw strip 0

/-- Ordered translated bands, with at least `L` between successive bands.
The equivalent pairwise form also covers the empty and singleton families. -/
def SeparatedBands {m : ℕ} (w L : ℝ) (a : Fin m → ℝ) : Prop :=
  ∀ i j, i < j → a i + w + L ≤ a j

/-- The actual joint restriction law, retaining every test in each band. -/
def jointLaw {m : ℕ} (w : ℝ) (a : Fin m → ℝ) :
    Measure ((i : Fin m) → Fld (band w (a i))) :=
  stripLaw.map (fun h i => restrictField (band w (a i)) h)

/-- Independent copies of the marginal restrictions of the same strip GFF.
These are not zero-boundary GFFs on the individual rectangles. -/
def productLaw {m : ℕ} (w : ℝ) (a : Fin m → ℝ) :
    Measure ((i : Fin m) → Fld (band w (a i))) :=
  Measure.pi (fun i => stripLaw.map (restrictField (band w (a i))))

end CriticalFK.P07
