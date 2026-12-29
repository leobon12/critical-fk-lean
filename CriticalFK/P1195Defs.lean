import CriticalFK.P1064Defs
import CriticalFK.P465Push
import CriticalFK.P465Sign

/-! P1195: outer traces. The outer trace of a cell splits into a Gaussian part
(`Centered`) and the mean of the layer, a bounded function near the cell. For
the bounded function the constant trace is `Flat`: it is asked in ALL conformal
charts of one-sided collars, so it is carried by conformal maps which are defined
near the cell only. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical
namespace CriticalFK.P1195
open S10 P205
open P465 (L2)

/-- `q` maps the annulus `ρ < |z| < 1` conformally to an outer collar of `W`. -/
structure Collar (q : ℂ → ℂ) (W : Set ℂ) (ρ : ℝ) : Prop where
  pos : 0 ≤ ρ
  lt : ρ < 1
  diff : DifferentiableOn ℂ q {z | ρ < ‖z‖ ∧ ‖z‖ < 1}
  cont : ContinuousOn q {z | ρ < ‖z‖ ∧ ‖z‖ ≤ 1}
  inj : InjOn q {z | ρ < ‖z‖ ∧ ‖z‖ ≤ 1}
  rim : q '' Metric.sphere 0 1 = frontier (closure W)
  off : ∀ z, ρ < ‖z‖ → ‖z‖ < 1 → q z ∉ closure W

/-- The bounded function `g` has the constant outer trace `b` at the boundary of `W`,
in all charts of outer collars. -/
def Flat (g : ℂ → ℝ) (W : Set ℂ) (b : ℝ) : Prop :=
  ∀ q ρ, Collar q W ρ → ∀ (θ : ℝ) (ψ : ℝ → ℝ), AngularTest ψ →
    Tendsto (fun n => ∫ p : ℝ × ℝ, prof p.1 * ψ p.2 * g (q (cis θ * spot n p)))
      atTop (𝓝 (b * ∫ t, ψ t))

/-- The outer side of a window in the sphere. -/
def outer (W : Window) : Region := (closure (onSphere W))ᶜ

/-- After subtraction of the mean `m` all sleeves in all charts of `V` tend to zero. -/
def Centered {U : Window} (h : Fld U) (m : ℂ → ℝ) (V : Region) : Prop :=
  ∀ f : SphereMap, Extended f disc V → InjOn f (closure disc) →
    ∀ (θ : ℝ) (ψ : ℝ → ℝ), AngularTest ψ →
      Tendsto (fun n => h (transportedSleeve U f θ n ψ) -
        ∫ z, m z * transportedSleeve U f θ n ψ z) atTop (𝓝 0)

/-- A chart of the cell `i` of the layer, Borel in the layer. -/
structure Charts {U : Window} (P : Measure (Fld U)) (A : Fld U → Layer) (i : ℕ)
    (χ : Layer → ℂ → ℂ) : Prop where
  meas : ∀ z ∈ points dWin, Measurable fun a => χ a z
  conf : ∀ᵐ h ∂P, CellIndex U (A h) i →
    IsConformalBijection (χ (A h)) (points dWin) (points (cell U (A h) i))

/-- The field of the cell, read in the disk. -/
def inDisk {U : Window} (χ : ℂ → ℂ) (h : Fld U) : Fld dWin := pullAdd dWin χ (fun _ => 0) h

/-- The two-valued layer `B` of the window `V` is the image of the layer `A` of the disk. -/
structure Carried (V : Window) (χ : ℂ → ℂ) (A B : Layer) : Prop where
  mean : ∀ z ∈ points dWin, layerMean V B (χ z) = layerMean dWin A z
  cells : ∀ n, CellIndex V B n → ∃ j, CellIndex dWin A j ∧
    points (cell V B n) = χ '' points (cell dWin A j)

/-- All cells of the two-valued layer of the disk have the constant outer trace `c`. -/
def GoodDisk (c : ℝ) (k : Fld dWin) : Prop :=
  ∀ j, CellIndex dWin (L2 c dWin k) j →
    closure (points (cell dWin (L2 c dWin k) j)) ⊆ points dWin ∧
    Flat (layerMean dWin (L2 c dWin k)) (points (cell dWin (L2 c dWin k) j)) c

end CriticalFK.P1195
