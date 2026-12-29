import CriticalFK.P1071Outline
import IGBlueprint.Lib.N4_5O

/-! A scalar energy interface for alternating spatial Dirichlet projections. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P1071
open LQGMetric InteractingSLE InteractingSLE.LocalSets
open QuantumZipper (H)
open IGBlueprint.Lib.N4_5O (KV)

/-- The excess energy after `n` sweeps over the two complementary domains.
These are spatial Dirichlet projections, not sample-space conditional expectations. -/
def sweepDefect (n : ℕ) (A B : Set ℂ) (φ : TestOn upperHalfPlaneOpens) : ℝ :=
  ‖((fun x => (KV (H \ A)).starProjection ((KV (H \ B)).starProjection x))^[n]
    (QuantumZipper.Thm11Asm.covVec H φ))‖ ^ 2 -
      QuantumZipper.zeroGFFTestCov (H \ (A ∪ B)) φ φ

/-- An upper bound tending to zero forces a measurable version of an L2 variable. -/
theorem recorded_of_sq_le {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝒥 : MeasurableSpace Ω} {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hYm : Measurable[𝒥] Y)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ n, ∫ ω, (X ω - Y ω) ^ 2 ∂P ≤ e n) :
    ∃ Z : Ω → ℝ, Measurable[𝒥] Z ∧ X =ᵐ[P] Z := by
  refine ⟨Y, hYm, ?_⟩
  have hz : ∫ ω, (X ω - Y ω) ^ 2 ∂P = 0 :=
    le_antisymm (ge_of_tendsto' he hb) (integral_nonneg fun _ => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (hX.sub hY).integrable_sq).1 hz
  filter_upwards [hae] with ω hω
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hω)

end CriticalFK.P1071
