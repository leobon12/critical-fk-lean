import CriticalFK.P1085Plan
import CriticalFK.P202Fibre

/-! P1169: interfaces for the traces of a disk field on both sides of a wall.
`sideChart` is an arbitrary choice for every region, so a trace has to hold in
ALL charts of the region at once. The outer side of a loop is read from local
sets ("screens") on which the loop has just been completed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1169
open S10 P38

/-- The constant trace `c` in all extended charts of the region. -/
def FullTrace {U : Window} (h : Fld U) (V : Region) (c : ℝ) : Prop :=
  ∀ f : SphereMap, Extended f disc V → InjOn f (closure disc) → AngularTrace h f c

/-- After subtraction of the mean `m`, all sleeves in all charts of `V` tend to zero. -/
def Centered {U : Window} (h : Fld U) (m : ℂ → ℝ) (V : Region) : Prop :=
  ∀ f : SphereMap, Extended f disc V → InjOn f (closure disc) →
    ∀ θ : ℝ, ∀ ψ : ℝ → ℝ, AngularTest ψ →
      Tendsto (fun n => h (transportedSleeve U f θ n ψ) -
        ∫ z, m z * transportedSleeve U f θ n ψ z) atTop (𝓝 0)

/-- The two spherical sides of the boundary of a plane window. -/
def region (W : Window) : Bool → Region
  | false => onSphere W
  | true => (closure (onSphere W))ᶜ

/-- The conditional Gaussian prescription of a field, given the closed set and the labels. -/
def Prescribed {U : Window} (P : Measure (Fld U)) (A : Layer) : Prop :=
  ∀ φ : Test U, ∫ T, cis (T φ) ∂P =
    charGaussian (∫ z, layerMean U A z * φ z) (greenCov (points U \ A.trace) φ φ)

/-- A thin layer with bounded labels. -/
def Tame (U : Window) (A : Layer) : Prop :=
  ValidLayer U A ∧ volume (A.trace ∩ points U) = 0 ∧
    ∃ C : ℝ, ∀ n, CellIndex U A n → |A.label n| ≤ C

/-- Both sides of every cell with boundary inside the window. -/
def CellsCentered (U : Window) (A : Layer) (h : Fld U) : Prop :=
  ∀ n, CellIndex U A n → frontier (points (cell U A n)) ⊆ points U →
    ∀ e, Centered h (layerMean U A) (region (cell U A n) e)

/-- A local set which is a Borel function of the field. The identity contains
all tests, also those which cross the closed set. -/
structure Screen (U : Window) (c : ℝ) (B : Fld U → Layer) : Prop where
  meas : Measurable B
  tame : ∀ᵐ h ∂gffLaw U (fun _ => c), Tame U (B h)
  char : ∀ S : Set Layer, MeasurableSet S → ∀ φ : Test U,
    (∫ h in B ⁻¹' S, cis (h φ) ∂gffLaw U (fun _ => c)) =
      ∫ h in B ⁻¹' S, charGaussian (∫ z, layerMean U (B h) z * φ z)
        (greenCov (points U \ (B h).trace) φ φ) ∂gffLaw U (fun _ => c)

/-- The layers `A k` show the loop around the window `W` from outside: up to
an arbitrarily small neighbourhood of ONE point `x` (the root of the loop) the
mean near the loop is the constant `b`. -/
def Screened (U : Window) (A : ℕ → Layer) (W : Window) (b : ℝ) : Prop :=
  ∃ x : ℂ, ∃ C : ℝ, ∀ δ > 0, ∃ k n, CellIndex U (A k) n ∧ cell U (A k) n = W ∧
    (∀ z, |layerMean U (A k) z| ≤ C) ∧
    ∀ y ∈ frontier (points W), δ ≤ ‖y - x‖ →
      ∀ᶠ z in 𝓝 y, z ∉ closure (points W) → z ∉ (A k).trace → layerMean U (A k) z = b

/-- Countably many screens show every loop of every generation, from inside
with its own height and from outside with the height of its parent. -/
def NodeScreens : Prop := ∀ U : Window, S43.BoundedDisk U → ∀ c : ℝ,
  ∃ B : ℕ → Fld U → Layer, (∀ k, Screen U c (B k)) ∧
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ i s, S43.ActiveNode U c h (i :: s) →
      (∃ k n, CellIndex U (B k h) n ∧ cell U (B k h) n = (S43.nodeState U c h (i :: s)).1 ∧
        (B k h).label n = (S43.nodeState U c h (i :: s)).2) ∧
      Screened U (fun k => B k h) (S43.nodeState U c h (i :: s)).1 (S43.nodeState U c h s).2

/-- Both traces of every loop of the nested tree, in all charts. -/
def NodeTraces : Prop := ∀ U : Window, S43.BoundedDisk U → ∀ c : ℝ,
  ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ i s, S43.ActiveNode U c h (i :: s) →
    FullTrace h (region (S43.nodeState U c h (i :: s)).1 false) (S43.nodeState U c h (i :: s)).2 ∧
    FullTrace h (region (S43.nodeState U c h (i :: s)).1 true) (S43.nodeState U c h s).2

end CriticalFK.P1169
