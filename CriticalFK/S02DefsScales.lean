import CriticalFK.S02DefsAnnuli
import CriticalFK.S01DefsLocal
import Mathlib.Probability.Independence.Basic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

def scaleRadius (Λ : ℝ) (j : ℕ) : ℝ := Λ ^ (-(j : ℤ))

/-- The smooth averaging test is supported strictly inside A'', with mass one.
It is a parameter: all constants in (2.7) may depend on this fixed test. -/
def AnnularPin (ρ : Test annulusA) : Prop :=
  (∫ z : ℂ, ρ z) = 1 ∧ tsupport ρ ⊆ (annulusDouble : Set ℂ) ∧ ∀ z, 0 ≤ ρ z

/-- A rescaled restriction without a charge term. -/
def rescaledField (h : PlaneField) (p : ℂ) (r : ℝ) : Fld annulusA :=
  pullAdd annulusA (fun z => p + r * z) (fun _ => 0) h

/-- Specification of the finite orthogonal Markov decomposition MODULO CONSTANTS.
Dirichlet pieces are jointly independent, and their entire vector is independent
of the harmonic vector. No independence between harmonic scales is asserted. -/
def AnnularDecomposition (Λ : ℝ) (p : ℂ) (m : ℕ) (ρ : Test annulusA)
    (X : PlaneField → Fin (m + 1) → Fld annulusA)
    (H : PlaneField → Fin (m + 1) → ℂ → ℝ) : Prop :=
  Measurable X ∧ Measurable H ∧
  (∀ i, GFF S01.wholePlaneLaw (fun h => X h i) (fun _ => 0)) ∧
  iIndepFun (fun i h => X h i) S01.wholePlaneLaw ∧
  IndepFun X H S01.wholePlaneLaw ∧
  ∀ᵐ h ∂S01.wholePlaneLaw, ∀ i : Fin (m + 1),
    Harmonic (annulusA : Set ℂ) (H h i) ∧
    (∫ z, H h i z * ρ z) = 0 ∧
    S01.pin ρ (rescaledField h p (scaleRadius Λ (m + i.val))) =
      S01.pin ρ (X h i + regular annulusA (H h i))

/-- Total choice of the common harmonic projection in rescaled, centered form.
Existence and law are asserted by E2_7_decomposition, not assumed here. -/
def harmonicProjection (Λ : ℝ) (p : ℂ) (m : ℕ) (ρ : Test annulusA) :
    PlaneField → Fin (m + 1) → ℂ → ℝ :=
  Classical.epsilon (fun H => ∃ X, AnnularDecomposition Λ p m ρ X H)

def harmonicEnergy (Λ : ℝ) (p : ℂ) (m : ℕ) (ρ : Test annulusA)
    (h : PlaneField) : ℝ :=
  ∑ i : Fin (m + 1), ∫ z in (annulusDouble : Set ℂ),
    (harmonicProjection Λ p m ρ h i z) ^ 2

/-- Square grid at spacing Λ^(-2m)/10; bounded patches have finitely many centers. -/
def gridCenter (Λ : ℝ) (m : ℕ) (ij : ℤ × ℤ) : ℂ :=
  ((scaleRadius Λ (2 * m) / 10 : ℝ) : ℂ) *
    ((ij.1 : ℂ) + (ij.2 : ℂ) * Complex.I)

def geodesic {U : Window} (d : U × U → ℝ≥0∞) (L : ℝ) (γ : ℝ → U) : Prop :=
  0 < L ∧ ContinuousOn γ (Icc 0 L) ∧
    ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, d (γ s, γ t) = ENNReal.ofReal |t - s|

theorem scaleRadius_zero (Λ : ℝ) : scaleRadius Λ 0 = 1 := by simp [scaleRadius]
theorem gridCenter_origin (Λ : ℝ) (m : ℕ) : gridCenter Λ m (0, 0) = 0 := by
  simp [gridCenter]

/-- First/last radial hitting times in a fixed compact time interval. Real
sInf/sSup are total; the sharp-geodesic proposition separately asserts that the
selected times are actual hits and in the interval, so empty defaults are never
used as a hitting theorem. -/
def radialHits {U : Window} (γ : ℝ → U) (p : ℂ) (R a b : ℝ) : Set ℝ :=
  {t | t ∈ Icc a b ∧ ‖(γ t : ℂ) - p‖ = R}

def firstRadialHit {U : Window} (γ : ℝ → U) (p : ℂ) (R a b : ℝ) : ℝ :=
  sInf (radialHits γ p R a b)

def lastRadialHit {U : Window} (γ : ℝ → U) (p : ℂ) (R a b : ℝ) : ℝ :=
  sSup (radialHits γ p R a b)

theorem radialHits_singleton {U : Window} (γ : ℝ → U) (p : ℂ) (R a : ℝ)
    (h : ‖(γ a : ℂ) - p‖ = R) : radialHits γ p R a a = {a} := by
  ext t
  simp only [radialHits, mem_setOf_eq, Set.mem_Icc, Set.mem_singleton_iff]
  constructor
  · intro ht
    exact le_antisymm ht.1.2 ht.1.1
  · rintro rfl
    exact ⟨⟨le_rfl, le_rfl⟩, h⟩

theorem firstRadialHit_singleton {U : Window} (γ : ℝ → U) (p : ℂ) (R a : ℝ)
    (h : ‖(γ a : ℂ) - p‖ = R) : firstRadialHit γ p R a a = a := by
  simp [firstRadialHit, radialHits_singleton γ p R a h]

theorem lastRadialHit_singleton {U : Window} (γ : ℝ → U) (p : ℂ) (R a : ℝ)
    (h : ‖(γ a : ℂ) - p‖ = R) : lastRadialHit γ p R a a = a := by
  simp [lastRadialHit, radialHits_singleton γ p R a h]

end CriticalFK.S02
