import CriticalFK.P1491Start
import CriticalFK.P1491Follow
import CriticalFK.P1491Tight

/-! P1491: the statements on limits and laws from which both goals are assembled (`P1491Assembly`). -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P1491
open I01 P579

/-- The main limit: along a subsequence the disk in use is the disk of a fixed jump, and the limit sets exist. -/
def MainLimit : Prop := Drawing → ∀ (red : Bool) (d : ℕ) (e : PassageCase), e.Valid d →
  ∀ ρ : ℕ → ℝ, Tendsto ρ atTop atTop → ∀ (w : ℕ → PalmSample × TargetedSample) (J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2)
    (h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere),
    (∀ n, Tested e (ρ n) (unitPerimeter (ρ n)) (w n).2) → (∃ τ : ℚ, ∀ n, (w n).2.base = ⌊(τ : ℝ) * ρ n⌋₊) → (∀ n, Coloured.joinedAt red (w n).2.main.2 = some (J n)) →
    (∀ n, ChartFor red (w n).1 (w n).2 (J n) (h n)) → ∀ s X view σ,
    Traced ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ → ∃ θ : ℕ → ℕ, StrictMono θ ∧
      (e.hasHelper = true → ∃ j c, X.piece j = some c ∧ ∀ n, σ j (θ n) = ((w (θ n)).2.aperture e (ρ (θ n))).step) ∧
      ∃ N F, MainSets red e (ρ ∘ θ) (fun n => (w (θ n)).2) (fun n => J (θ n)) (fun n => h (θ n)) (view '' closedBall 0 1) N F

/-- The limit of beginning and end of the inner exploration, drawn as a main exploration. -/
def StartLimit : Prop := Drawing → ∀ (red : Bool) (d : ℕ) (e : PassageCase), e.Valid d → e.hasHelper = true →
  ∀ ρ : ℕ → ℝ, Tendsto ρ atTop atTop → ∀ (y : ℕ → TargetedSample) (w : ℕ → PalmSample × TargetedSample)
    (J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2) (h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere),
    (∀ n, Tested e (ρ n) (unitPerimeter (ρ n)) (y n)) → (∀ n, IsCore e (ρ n) (y n) (w n).2) →
    (∀ n, Coloured.joinedAt red (w n).2.main.2 = some (J n)) → (∀ n, ChartFor red (w n).1 (w n).2 (J n) (h n)) → ∀ s X view σ,
    Traced ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ → ∃ θ : ℕ → ℕ, StrictMono θ ∧
      ∃ N F, StartSets e (ρ ∘ θ) (fun n => drawnMain red (w (θ n)).2 (J (θ n))) (fun n => coreSlot e (ρ (θ n)) (y (θ n)))
        (fun n => h (θ n)) (view '' closedBall 0 1) N F

/-- The disk in use with its inner exploration, against the main disk of an ordinary sample. -/
def InnerLaw : Prop := ∀ (red : Bool) (d : ℕ) (e : PassageCase) (δ : TargetedDesign), e.Valid d → e.hasHelper = true → δ.Valid →
  ∀ η : ℝ≥0, 0 < η → ∃ δ' : TargetedDesign, δ'.Valid ∧ ∃ C : ℝ≥0, ∀ᶠ r : ℝ in atTop, ∀ S : Set TargetedSample,
    pairedLaw red e δ r (unitPerimeter r) {w | Tested e r (unitPerimeter r) w.2 ∧ ∀ y', IsCore e r w.2 y' → y' ∈ S} ≤
      C * targetedLaw e δ' r (unitPerimeter r) S + η

/-- Two charts of the disk in use: what is separated in the chart of the sphere in which it is the main disk is separated in the first one. -/
def Compare : Prop := Drawing → ∀ (red : Bool) (d : ℕ) (e : PassageCase), e.Valid d → e.hasHelper = true → ∀ c > 0, ∀ κ > 0,
  ∀ ρ : ℕ → ℝ, Tendsto ρ atTop atTop → ∀ (w w' : ℕ → PalmSample × TargetedSample) (J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2)
    (h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere) (J' : ∀ n, JoinedDisk (w' n).2.main.1 (w' n).2.main.2)
    (h' : ∀ n, ST1.FlagSphere (ST1.representative (J' n).sample.1).1.val → ST1.Sphere) (ψ : ℂ → ST1.Sphere) (γ : ℝ → ST1.Sphere),
    (∀ n, Tested e (ρ n) (unitPerimeter (ρ n)) (w n).2) → (∀ n, IsCore e (ρ n) (w n).2 (w' n).2) →
    (∀ n, Coloured.joinedAt red (w n).2.main.2 = some (J n)) → (∀ n, ChartFor red (w n).1 (w n).2 (J n) (h n)) →
    (∀ n, Coloured.joinedAt red (w' n).2.main.2 = some (J' n)) → (∀ n, ChartFor red (w' n).1 (w' n).2 (J' n) (h' n)) →
    Disc (fun n => (usedDisk red e (ρ n) (w n).2 (J n)).cell) h ψ → Follows (fun n => usedDisk red e (ρ n) (w n).2 (J n)) h γ →
    (∀ n, Wide (Coloured.interiorAt red (J' n)) (h' n) c κ) → (∀ n, LongRim (Coloured.interiorAt red (J' n)) (h' n) c) →
    (∀ n, StartSep e (ρ n) (unitPerimeter (ρ n)) (drawnMain red (w' n).2 (J' n)) (coreSlot e (ρ n) (w n).2) (h' n) c) →
    ∃ c' > 0, ∀ᶠ n in atTop, HelperSep red e (ρ n) (unitPerimeter (ρ n)) (w n).2 (J n) (h n) c'

end CriticalFK.P1491
