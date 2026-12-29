import CriticalFK.S02DefsMetric

/-! D2.11. Closed crossing bands and arbitrary (not necessarily simple) loops.
All infima take values in ℝ≥0∞, so an empty admissible family costs infinity.
Success is a predicate; its measurability is not built into its definition. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

def annulus (a b : ℝ) : Window :=
  ⟨{z : ℂ | a < ‖z‖ ∧ ‖z‖ < b},
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)⟩

abbrev annulusA : Window := annulus (1 / 2) 8
abbrev annulusB : Window := annulus (9 / 10) (13 / 2)
abbrev annulusW : Window := annulus (4 / 5) 7
abbrev annulusPlus : Window := annulus (3 / 4) (29 / 4)
abbrev annulusDouble : Window := annulus (3 / 5) (39 / 5)

def InBand (p : ℂ) (r a b : ℝ) (z : ℂ) : Prop :=
  a * r ≤ ‖z - p‖ ∧ ‖z - p‖ ≤ b * r

def BandCrossing {U : Window} (p : ℂ) (r a b : ℝ)
    (γ : C(unitInterval, U)) : Prop :=
  ‖(γ 0 : ℂ) - p‖ = a * r ∧ ‖(γ 1 : ℂ) - p‖ = b * r ∧
    ∀ t, InBand p r a b (γ t)

def crossingCost {U : Window} (d : U × U → ℝ≥0∞) (p : ℂ) (r a b : ℝ) : ℝ≥0∞ :=
  ⨅ (γ : C(unitInterval, U)) (_ : BandCrossing p r a b γ), rawLength d γ

/-- Winding one via a continuous argument lift. This allows self intersections,
requires avoidance of the center, and fixes orientation rather than |index|=1. -/
def WindsOne {U : Window} (γ : C(unitInterval, U)) (p : ℂ) : Prop :=
  γ 0 = γ 1 ∧ (∀ t, (γ t : ℂ) ≠ p) ∧
    ∃ θ : C(unitInterval, ℝ), θ 1 - θ 0 = 2 * Real.pi ∧
      ∀ t, (γ t : ℂ) - p = (‖(γ t : ℂ) - p‖ : ℂ) *
        Complex.exp ((θ t : ℂ) * Complex.I)

def RingLoop {U : Window} (p : ℂ) (r a b : ℝ)
    (γ : C(unitInterval, U)) : Prop :=
  WindsOne γ p ∧ ∀ t, InBand p r a b (γ t)

def loopCost {U : Window} (d : U × U → ℝ≥0∞) (p : ℂ) (r a b : ℝ) : ℝ≥0∞ :=
  ⨅ (γ : C(unitInterval, U)) (_ : RingLoop p r a b γ), rawLength d γ

/-- Definition 2.11 verbatim, with positive radii and costs made explicit. -/
def Successful {U : Window} (d e : U × U → ℝ≥0∞) (δ C : ℝ) (p : ℂ) (r : ℝ) : Prop :=
  0 < δ ∧ 0 < C ∧ 0 < r ∧ Metric.closedBall p (8 * r) ⊆ (U : Set ℂ) ∧
  (∀ γ : C(unitInterval, U), BandCrossing p r 2 4 γ →
    e (γ 0, γ 1) ≤ ENNReal.ofReal (1 + δ) * rawLength d γ) ∧
  (∀ x y : U, ‖(x : ℂ) - p‖ = 2 * r → ‖(y : ℂ) - p‖ = 2 * r →
    d (x, y) ≤ ENNReal.ofReal C * crossingCost d p r 2 4) ∧
  ∃ γ : C(unitInterval, U), WindsOne γ p ∧
    (∀ t, 2 * r < ‖(γ t : ℂ) - p‖ ∧ ‖(γ t : ℂ) - p‖ < 3 * r) ∧
    rawLength e γ < ⊤ ∧ rawLength e γ ≤ ENNReal.ofReal C * crossingCost d p r 1 2

/-- Small successful displaced annuli at every point of a fixed set. -/
def AllPointSuccess {U : Window} (d e : U × U → ℝ≥0∞)
    (K : Set ℂ) (δ C : ℝ) : Prop :=
  ∀ x ∈ K, ∀ ε : ℝ, 0 < ε → ∃ p : ℂ, ∃ r : ℝ,
    0 < r ∧ r < ε ∧ ‖p - x‖ < r / 2 ∧ Successful d e δ C p r

/-- Internal distance between the two compact circles, not constrained path cost. -/
def circleSeparation {U : Window} (d : U × U → ℝ≥0∞) (a b : ℝ) : ℝ≥0∞ :=
  ⨅ (x : U) (y : U) (_ : ‖(x : ℂ)‖ = a) (_ : ‖(y : ℂ)‖ = b), d (x, y)

/-- The sufficient B-internal tests from p.22. The new entries are evaluated at
ψ-images, and the loop is in the NEW closed ring [2.25,2.75]. -/
def LocalTests (d e : P02.Distance annulusB) (ψ : ℂ → ℂ) (δ C : ℝ) : Prop :=
  (∀ x y : annulusB, ‖(x : ℂ)‖ = 2 → ‖(y : ℂ)‖ = 4 →
    ∃ hx : ψ x ∈ (annulusB : Set ℂ), ∃ hy : ψ y ∈ (annulusB : Set ℂ),
      e (⟨ψ x, hx⟩, ⟨ψ y, hy⟩) ≤ ENNReal.ofReal (1 + δ) * d (x, y)) ∧
  (∀ x y : annulusB, ‖(x : ℂ)‖ = 2 → ‖(y : ℂ)‖ = 2 →
    d (x, y) ≤ ENNReal.ofReal C * circleSeparation d 2 4) ∧
  ∃ γ : C(unitInterval, annulusB), RingLoop 0 1 (9 / 4) (11 / 4) γ ∧
    rawLength e γ < ⊤ ∧ rawLength e γ ≤ ENNReal.ofReal C * circleSeparation d 1 2

/-- Coupled annulus inputs use the same Dirichlet field and deterministic
addition. The charge is applied to the inverse normalized coordinate. -/
def oldAnnulusInput (h : Fld annulusA) (u : ℂ → ℝ) : Fld annulusB :=
  restrictField annulusB (h + regular annulusA u)

def newAnnulusInput (h : Fld annulusA) (u : ℂ → ℝ)
    (f g : ℂ → ℂ) (p : ℂ) (r : ℝ) : Fld annulusB :=
  let ψinv := normalizedInverse f g p r
  pullAdd annulusB ψinv (fun z => 2 * Real.log ‖deriv ψinv z‖)
    (h + regular annulusA u)

def annulusTestEvent (M : P02.MetricRule) (f g : ℂ → ℂ)
    (p : ℂ) (r δ C : ℝ) (u : ℂ → ℝ) : Set (Fld annulusA) :=
  {h | LocalTests (M annulusB (oldAnnulusInput h u))
    (M annulusB (newAnnulusInput h u f g p r)) (normalizedMap f p r) δ C}

/-- A raw loop of winding one cannot pass through its center. -/
theorem windsOne_avoids {U : Window} {γ : C(unitInterval, U)} {p : ℂ}
    (h : WindsOne γ p) (t : unitInterval) : (γ t : ℂ) ≠ p := h.2.1 t

theorem crossingCost_le {U : Window} (d : U × U → ℝ≥0∞)
    (p : ℂ) (r a b : ℝ) (γ : C(unitInterval, U)) (hγ : BandCrossing p r a b γ) :
    crossingCost d p r a b ≤ rawLength d γ :=
  iInf_le_of_le γ (iInf_le_of_le hγ le_rfl)

theorem successful_radius_pos {U : Window} {d e : U × U → ℝ≥0∞}
    {δ C r : ℝ} {p : ℂ} (h : Successful d e δ C p r) : 0 < r := h.2.2.1

end CriticalFK.S02
