import CriticalFK.S02DefsTorus

/-! Correct continuous-process coding. The initial raw-product
specification is withdrawn. Its deterministic Fourier covariance is reused. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

abbrev TorusContinuousSample := C(Ioi (0 : ℝ) × ℂ, ℝ)
instance : MeasurableSpace TorusContinuousSample := borel TorusContinuousSample
instance : BorelSpace TorusContinuousSample := ⟨rfl⟩

def torusCircleValue (X : TorusContinuousSample) (ε : ℝ) (z : ℂ) : ℝ :=
  if hε : 0 < ε then X (⟨ε, hε⟩, z) else 0

def ContinuousTorusCircleSpecification (P : Measure TorusContinuousSample) : Prop :=
  IsProbabilityMeasure P ∧
  IsGaussianProcess (fun i : Ioi (0 : ℝ) × ℂ => fun X : TorusContinuousSample => X i) P ∧
  (∀ ε > 0, ∀ z, ∫ X, torusCircleValue X ε z ∂P = 0) ∧
  (∀ ε > 0, ∀ δ > 0, ∀ z w,
    cov[fun X => torusCircleValue X ε z, fun X => torusCircleValue X δ w; P] =
      torusCircleCovariance ε δ z w) ∧
  ∀ᵐ X ∂P, ∀ ε > 0, ∀ z : ℂ, ∀ k : ℤ × ℤ,
    torusCircleValue X ε (z + (k.1 : ℂ) + (k.2 : ℂ) * Complex.I) = torusCircleValue X ε z

def continuousTorusCircleLaw : Measure TorusContinuousSample :=
  Classical.epsilon ContinuousTorusCircleSpecification

theorem torusCircleValue_nonpos (X : TorusContinuousSample) {ε : ℝ} (hε : ε ≤ 0)
    (z : ℂ) : torusCircleValue X ε z = 0 := by
  simp [torusCircleValue, not_lt.mpr hε]

theorem torusCircleValue_continuous (X : TorusContinuousSample) {ε : ℝ} (hε : 0 < ε) :
    Continuous (torusCircleValue X ε) := by
  have he : torusCircleValue X ε = (fun z : ℂ => X (⟨ε, hε⟩, z)) := by
    funext z
    exact dif_pos hε
  rw [he]
  exact X.continuous.comp (continuous_const.prodMk continuous_id)

end CriticalFK.S02
