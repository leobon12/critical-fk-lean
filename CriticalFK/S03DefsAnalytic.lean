import CriticalFK.S03DefsDisks
import CriticalFK.F02Definitions

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Classical
namespace CriticalFK.S03

/-- Raw spectral data. No existence, regularity, or normalization is a field. -/
structure Cut where
  left : ℝ
  right : ℝ
  rho : ℝ → ℝ

def c (x : ℝ) : ℝ := 1 / (2*x)
def alpha (x : ℝ) (C : Cut) : ℝ := c x - C.right
def beta (x : ℝ) (C : Cut) : ℝ := c x - C.left
def cutA (x : ℝ) (C : Cut) : ℝ := alpha x C ^ 2
def cutB (x : ℝ) (C : Cut) : ℝ := beta x C ^ 2
def cutDensity (x : ℝ) (C : Cut) (t : ℝ) : ℝ := C.rho (c x - sqrt t)

/-- Symmetric deletion in the original y coordinate. -/
def truncatedResolvent (x : ℝ) (C : Cut) (y ε : ℝ) : ℝ :=
  (∫ w in C.left..y-ε, (1/(y-w) + 1/(2*c x-y-w))*C.rho w) +
    ∫ w in y+ε..C.right, (1/(y-w) + 1/(2*c x-y-w))*C.rho w

/-- A conclusion predicate, used to totalize the selection. Its truth is U3.resolvent.
Local C¹ regularity is the explicit repair needed for symmetric PV substitution. -/
def IsResolvent (x : ℝ) (C : Cut) : Prop :=
  C.left ≤ 0 ∧ 0 < C.right ∧ |C.left| ≤ C.right ∧ C.right ≤ cStar ∧
  C.right < c x ∧ ContinuousOn C.rho (Icc C.left C.right) ∧
  ContDiffOn ℝ 1 C.rho (Ioo C.left C.right) ∧
  C.rho C.left = 0 ∧ C.rho C.right = 0 ∧
  (∀ y ∈ Ioo C.left C.right, 0 < C.rho y) ∧
  (∫ y in C.left..C.right, C.rho y) = 1 ∧
  (∀ p : ℕ, F p x = ∫ y in C.left..C.right, y^p * C.rho y) ∧
  ∀ y ∈ Ioo C.left C.right,
    Tendsto (truncatedResolvent x C y) (𝓝[>] 0) (𝓝 (y/2))

/-- Selection is total even before the one-cut theorem is proved. -/
def spectralCut (x : ℝ) : Cut :=
  if H : ∃ C, IsResolvent x C then H.choose else ⟨0, 0, fun _ => 0⟩

def A (x : ℝ) : ℝ := cutA x (spectralCut x)
def betaSq (x : ℝ) : ℝ := cutB x (spectralCut x)
def r (x t : ℝ) : ℝ := cutDensity x (spectralCut x) t
def sigma (x : ℝ) : ℝ := A x / betaSq x
def eta (x : ℝ) : ℝ := c x / F03.moment (A x) (betaSq x) (-1)

/-- The even degree-two disk series, defined coefficientwise without sqrt branches. -/
def G (z : ℂ) : ℂ := ∑' n : ℕ,
  ((diskCoefficient 2 (2*n)).toReal * X^(2*n) : ℝ) * z^n

def sphereSeries (w : ℂ) : ℂ := ∑' n : ℕ, (Z n : ℂ) * w^n

def treeSeries (w : ℂ) : ℂ :=
  ∑' n : ℕ, ((Nat.choose (2*n) n : ℂ) / (n+1)) * (3*w)^n

/-- Root-protected cores are the existing ST1 maps with no nonroot leaf edge. -/
def IsCore {n : ℕ+} (M : ST1.Decorated n) : Prop :=
  ∀ a : ST1.Dart n, a.1 ≠ 0 → M.1.val a ≠ a

def coreCoefficient (n : ℕ) : ℝ := if hn : 0 < n then
  ∑ M : ST1.F ⟨n, hn⟩, if IsCore (ST1.representative M) then
    (ST1.FiniteModel.classWeight M : ℝ) else 0 else 0

def coreSeries (w : ℂ) : ℂ := ∑' n : ℕ, (coreCoefficient n : ℂ) * w^n

def nearCritical (lam : ℝ) (p : ℕ) : ℝ := X * exp (-lam * v p)
def densityThreshold (lam : ℝ) : ℝ := π * sqrt (lam/2)

/-- Auxiliary predicates separate common analytic obligations from their users. -/
def HilbertData (a b q : ℝ) (R : ℝ → ℝ) : Prop :=
  0 < a ∧ a < b ∧ ContinuousOn R (Icc a b) ∧
  ContDiffOn ℝ 1 R (Ioo a b) ∧ R a = 0 ∧ R b = 0 ∧ F03.HilbertEquation a b q R

def InverseBranch (S : ℂ → ℂ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < π → ∃ R : ℝ, 0 < R ∧
    DifferentiableOn ℂ S (F03.smallSector ε R) ∧
    ∀ δ ∈ F03.smallSector ε R, F03.deltaOfSigma (S δ) = δ ∧
      deriv F03.deltaOfSigma (S δ) ≠ 0) ∧
  F03.SectorEquivalent S (fun δ => 4*δ / Complex.log (1/δ)^2) ∧
  F03.SectorEquivalent (deriv S) (fun δ => 4 / Complex.log (1/δ)^2) ∧
  (∃ R : ℝ, 0 < R ∧ ∀ δ : ℝ, 0 < δ → δ < R →
    S (δ : ℂ) = (sigma (X * sqrt (1-δ)) : ℂ))

def SectorContinuation (H : ℂ → ℂ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < π → ∃ R : ℝ, 0 < R ∧
    DifferentiableOn ℂ H (F03.smallSector ε R)) ∧
  (∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, ‖z‖ < 1 → ‖1-z‖ < R → H (1-z) = G z)

example (q : ℝ) : c q = 1 / (2*q) := rfl
example (x : ℝ) (H : ¬∃ C, IsResolvent x C) :
    spectralCut x = ⟨0, 0, fun _ => 0⟩ := by simp [spectralCut, H]
example : nearCritical 0 2 = X := by simp [nearCritical]
example : treeSeries 0 = 1 := by
  rw [treeSeries, tsum_eq_single 0]
  · norm_num
  · intro n hn; simp [hn]
end CriticalFK.S03
