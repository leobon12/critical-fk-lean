import CriticalFK.P02Definitions
import CriticalFK.P03Definitions
import CriticalFK.ST2Law

/-! S02 owns the planar local metric interface. The already published P02
objects are its canonical definitions: they are imported, never copied.
`localMetric` is total; its specification is L2_10, not a field of this definition.
Fields retain the IGBlueprint test-cylinder sigma algebra; distance codes have
compact-open topology and its Borel sigma algebra (P02.Distance). -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

/-- One all-height version, chosen before the field law and chart. -/
def localMetric (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) : P02.MetricRule :=
  Classical.epsilon (P02.LocalMetricSystem ξ D)

/-- New coordinates U to old coordinates V, with an explicit inverse on V.
No global conformal extension outside the two windows is assumed. -/
structure CoordinateChange (U V : Window) where
  forward : ℂ → ℂ
  inverse : ℂ → ℂ
  conformal : SupercriticalConformalCovariance.IsConformalBijection forward U V
  inverse_conformal : SupercriticalConformalCovariance.IsConformalBijection inverse V U
  left_inverse : ∀ z ∈ (U : Set ℂ), inverse (forward z) = z
  right_inverse : ∀ z ∈ (V : Set ℂ), forward (inverse z) = z

def CoordinateChange.pull {U V : Window} (f : CoordinateChange U V)
    (h : Fld V) : Fld U :=
  SupercriticalConformalCovariance.confPullbackField 2 f.conformal h

def CoordinateChange.push {U V : Window} (f : CoordinateChange U V)
    (h : Fld U) : Fld V :=
  SupercriticalConformalCovariance.confPullbackField 2 f.inverse_conformal h

/-- The transformed local distance, evaluated in the original coordinates. -/
def pulledDistance (M : P02.MetricRule) {U V : Window}
    (f : CoordinateChange U V) (h : Fld U) : U × U → ℝ≥0∞ := fun xy =>
  M V (f.push h)
    (⟨f.forward xy.1, f.conformal.2.mapsTo xy.1.2⟩,
     ⟨f.forward xy.2, f.conformal.2.mapsTo xy.2.2⟩)

/-- Fixed similarities as a separate property of a local version. The map
is deterministic and the null set is uniform in endpoints, not in similarities. -/
def LocalSimilarity (M : P02.MetricRule) : Prop :=
  ∀ (U V : Window) (f : CoordinateChange U V),
    (∃ a b : ℂ, a ≠ 0 ∧ ∀ z ∈ (U : Set ℂ), f.forward z = a * z + b) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → Fld V), P02.LocallyAC V P h → ∀ᵐ ω ∂P, ∀ x y : U,
      M U (f.pull (h ω)) (x, y) = M V (h ω)
        (⟨f.forward x, f.conformal.2.mapsTo x.2⟩,
         ⟨f.forward y, f.conformal.2.mapsTo y.2⟩)

/-- Finite partition length for a distance function which has not yet been
proved continuous. This is P02.curveLength's formula, with a function input. -/
def rawLength {U : Window} (d : U × U → ℝ≥0∞) (γ : C(unitInterval, U)) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : ℕ → unitInterval) (_ : Monotone t) (_ : t 0 = 0) (_ : t n = 1),
    ∑ i ∈ Finset.range n, d (γ (t i), γ (t (i + 1)))

theorem rawLength_code {U : Window} (d : P02.Distance U) (γ : C(unitInterval, U)) :
    rawLength d γ = P02.curveLength d γ := rfl

/-- Normalization by the tangent similarity, including its rotation. -/
def normalizedMap (f : ℂ → ℂ) (p : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  (f (p + r * z) - f p) / (r * deriv f p)

/-- Inverse of the normalized map on its image; total also at zero scale. -/
def normalizedInverse (f g : ℂ → ℂ) (p : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  (g (f p + r * deriv f p * z) - p) / r

theorem normalizedMap_center (f : ℂ → ℂ) (p : ℂ) (r : ℝ) :
    normalizedMap f p r 0 = 0 := by simp [normalizedMap]

/-- The annular smooth bound modulo constants, with all derivatives through
order two. The infimum condition is expressed without a potentially empty
real infimum. M+η, for every η>0, is equivalent to inf_c norm(u-c) ≤ M. -/
def SmoothBoundModConstants (A : Set ℂ) (M : ℝ) (u : ℂ → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) u A ∧ ∀ η : ℝ, 0 < η → ∃ c : ℝ,
    ∀ z ∈ A, |u z - c| ≤ M + η ∧
      ‖fderiv ℝ u z‖ ≤ M + η ∧ ‖iteratedFDeriv ℝ 2 u z‖ ≤ M + η

/-- Uniform tightness as r↓0, with the cutoff allowed to depend on the error. -/
def TightAtZero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), P {ω | ENNReal.ofReal R < X r ω} ≤ ENNReal.ofReal ε

theorem tightAtZero_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    TightAtZero P (fun _ _ => 0) := by
  intro ε hε
  refine ⟨0, le_rfl, Filter.Eventually.of_forall ?_⟩
  intro r
  simp

end CriticalFK.S02
