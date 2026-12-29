import CriticalFK.P1246Plan
import LQGMetric.Field.HarmLocA
import IGBlueprint.Lib.N30_2Ker

/-! P1319: interfaces for the deterministic annular test construction. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1319
open S10 P801 P205 P1180 P1246

/-- Logarithmic distance from the circle in the selected disk chart.
The value at its centre is junk; all sources below stay at positive depth. -/
def depth (W : S10.Wall) (s : Side) (z : ℂ) : ℝ :=
  -Real.log ‖coord (sideChart W s) z‖

/-- Pullback of the radial density `b(-log |w|)/(2π |w|²)`.
The indicator excludes arbitrary inverse-chart values outside the side. -/
def source (W : S10.Wall) (s : Side) (b : ℝ → ℝ) (z : ℂ) : ℝ :=
  if z ∈ points (sideWindow W s) then
    b (depth W s z) * ‖deriv (coord (sideChart W s)) z‖ ^ 2 /
      (2 * Real.pi * ‖coord (sideChart W s) z‖ ^ 2)
  else 0

/-- Smooth one-dimensional ramps, with a very thin positive second-derivative
layer and a thicker negative layer. Smooth means `ℕ∞`, not analytic. -/
structure Profiles (d : ℝ) where
  a : ℕ → ℝ
  t : ℕ → ℝ
  G : ℕ → ℝ → ℝ
  b₁ : ℕ → ℝ → ℝ
  b₂ : ℕ → ℝ → ℝ
  a_pos : ∀ n, 0 < a n
  separated : ∀ n, 2 * a n < t n
  small : ∀ n, 2 * t n < d
  smooth_G : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (G n)
  smooth_b₁ : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (b₁ n)
  smooth_b₂ : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (b₂ n)
  nonneg_b₁ : ∀ n x, 0 ≤ b₁ n x
  nonneg_b₂ : ∀ n x, 0 ≤ b₂ n x
  supp_b₁ : ∀ n, tsupport (b₁ n) ⊆ Icc (a n) (2 * a n)
  supp_b₂ : ∀ n, tsupport (b₂ n) ⊆ Icc (t n) (2 * t n)
  low : ∀ n x, x ≤ a n / 2 → G n x = 0
  high : ∀ n x, 2 * t n ≤ x → G n x = 1
  second : ∀ n x, deriv (deriv (G n)) x = b₁ n x - b₂ n x
  mass_bound : ∀ n, (∫ x, b₁ n x) ≤ 2 / t n
  t_zero : Tendsto t atTop (𝓝 0)
  ratio_zero : Tendsto (fun n => a n / t n ^ 2) atTop (𝓝 0)

def Profiles.mono {d d' : ℝ} (P : Profiles d) (h : d ≤ d') : Profiles d' :=
  { P with small := fun n => (P.small n).trans_le h }

theorem Profiles.t_pos {d : ℝ} (P : Profiles d) (n : ℕ) : 0 < P.t n := by
  have := P.a_pos n
  have := P.separated n
  linarith

/-- The geometric part of an approach, before harmonicity and estimates. -/
structure Tests {d : ℝ} (W W₂ : S10.Wall) (s s₂ : Side) (P : Profiles d)
    (θ : ℕ → LQGMetric.MarkovZB.zsSub
      (points (sideWindow W s ⊓ sideWindow W₂ s₂)))
    (μ ν : ℕ → PlaneTest) (ρ : PlaneTest) : Prop where
  supp_mu : ∀ n, tsupport (μ n) ⊆ points (sideWindow W s ⊓ sideWindow W₂ s₂)
  supp_nu : ∀ n, tsupport (ν n) ⊆ points (sideWindow W s ⊓ sideWindow W₂ s₂)
  supp_rho : tsupport ρ ⊆ points (sideWindow W s ⊓ sideWindow W₂ s₂)
  mu_nonneg : ∀ n z, 0 ≤ μ n z
  split : ∀ n, lap (θ n) = μ n - ν n + ρ
  nu_eq : ∀ n z, ν n z = source W₂ s₂ (P.b₁ n) z
  reaches : Reaches (sideWindow W s ⊓ sideWindow W₂ s₂) (sideWindow W₂ s₂) θ

theorem harmonic_lap_zero {A : Window} {g : PlaneField} {v : ℂ → ℝ}
    (hv : Harmonic (points A) v)
    (hg : ∀ φ : PlaneTest, tsupport φ ⊆ points A → g φ = ∫ z, v z * φ z)
    (θ : LQGMetric.MarkovZB.zsSub (points A)) : g (lap θ) = 0 := by
  rw [hg _ ((tsupport_lap θ).trans θ.2.2.2)]
  exact LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic A.isOpen hv
    (LQGMetric.MarkovZB.zsTest θ.2) θ.2.2.2

theorem source_nonneg (W : S10.Wall) (s : Side) {b : ℝ → ℝ}
    (hb : ∀ x, 0 ≤ b x) (z : ℂ) : 0 ≤ source W s b z := by
  unfold source
  split_ifs
  · exact div_nonneg (mul_nonneg (hb _) (sq_nonneg _))
      (mul_nonneg (by positivity) (sq_nonneg _))
  · exact le_rfl

theorem source_eq_zero (W : S10.Wall) (s : Side) {b : ℝ → ℝ} {a u : ℝ}
    (hb : tsupport b ⊆ Icc a u) {z : ℂ} (hz : depth W s z ∉ Icc a u) :
    source W s b z = 0 := by
  have h : b (depth W s z) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hb h))
  simp [source, h]

#print axioms harmonic_lap_zero
end CriticalFK.P1319
