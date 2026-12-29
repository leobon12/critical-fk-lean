import SubcriticalLimit.MxBallot

/-! Models for P06. A pinned semicircle walk has covariance
`2 min(i,j) + ‖f‖²`: `s` is a unit-variance walk and `f` is its
orthogonal initial Gaussian coordinate. The pin and the spatial localization
fix a uniform bound on `‖f‖`. All measures below use the Borel sigma algebra
of real coordinates (and the given sigma algebra on the sample space). -/

noncomputable section
open MeasureTheory ProbabilityTheory PositiveQMetric
open scoped RealInnerProductSpace

namespace CriticalFK.P06

/-- The Hilbert vector of the variance-two semicircle average. -/
def semicircleVector {d : ℕ} (s : ℕ → WhiteNoiseIndex d)
    (f : WhiteNoiseIndex d) (i : ℕ) : WhiteNoiseIndex d :=
  Real.sqrt 2 • s i + f

/-- The endpoint tilt is separately defined for each endpoint `n`. -/
def endpointTilt {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ)
    (s : ℕ → WhiteNoiseIndex d) (f : WhiteNoiseIndex d) (n : ℕ) : Measure Ω :=
  P.withDensity (fun ω => ENNReal.ofReal
    (Real.exp (W (semicircleVector s f n) ω - ‖semicircleVector s f n‖ ^ 2 / 2)))

/-- Survival is tested only at the previous positive integer times.
The endpoint band may lie below the barrier. -/
def ballotEvent {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (y j : ℝ) : Set Ω :=
  {ω | X n ω ∈ Set.Icc (-y + j) (-y + j + 1) ∧
    ∀ i : ℕ, 1 ≤ i → i < n → -y ≤ X i ω}

end CriticalFK.P06
