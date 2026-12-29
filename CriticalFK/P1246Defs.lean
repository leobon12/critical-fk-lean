import CriticalFK.P1225Plan
import CriticalFK.P1209Law
import CriticalFK.P1180Tests

/-! P1246: the objects of the annulus estimate. `U` is the base side, `V` the other side, `O` the
union of the child cells; the closed complement of `V` is compact in `U`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1246
open S10 P801 P1018 P1065 P1180

/-- A joint record `𝒰` of the first layer of children AND of the other side. Its open set is the
part of the child cells in the other side, its mean `g'` is harmonic there with density `v'`. -/
structure IsUnion (d : Overlap) (P : Measure d.Ω) (ℛ 𝒰 : MeasurableSpace d.Ω)
    (g' : d.Ω → PlaneField) (v' : d.Ω → ℂ → ℝ) : Prop where
  child_le : d.child ≤ 𝒰
  record_le : ℛ ≤ 𝒰
  generated : @MeasurableSpace.CountablyGenerated d.Ω 𝒰
  full : FullRecordOn (mΩ := d.mΩ) 𝒰 P ⊤ d.G d.K g' (fun ω => d.childOpen ω ⊓ d.V ω)
  mean : ∀ᵐ ω ∂P, ω ∈ d.G → Harmonic (points (d.childOpen ω ⊓ d.V ω)) (v' ω) ∧
    ∀ φ : PlaneTest, tsupport φ ⊆ points (d.childOpen ω ⊓ d.V ω) → g' ω φ = ∫ z, v' ω z * φ z

/-- The closed complement of the other side is in the base side, but in no child cell. -/
def Outside (S : WallSystem) (W : S10.Wall) (s : Side) (W₂ : S10.Wall) (s₂ : Side) : Prop :=
  closure (W₂.side s₂.opp) ⊆ W.side s ∧
    ¬ ∃ X u, DirectChild S W s X ∧ X.side u ⊆ W.side s ∧ closure (W₂.side s₂.opp) ⊆ X.side u

/-- The functions `θ n` tend to one near the complement of `V`: they are eventually equal to one on
each compact set of points of `V` in one fixed neighbourhood of the complement. -/
def Reaches (A V : Window) (θ : ℕ → LQGMetric.MarkovZB.zsSub (points A)) : Prop :=
  ∃ N : Set Sph, IsOpen N ∧ closure (pt '' (points V)ᶜ) ⊆ N ∧
    ∀ L : Set ℂ, IsCompact L → pt '' L ⊆ N → L ⊆ points V → ∀ᶠ n in atTop, ∀ z ∈ L, (θ n).1 z = 1

/-- Test functions on the annulus `A` for a harmonic mean `g` with value `e` at the complement of
`V`. The Laplacian of `θ n` is `μ n - ν n + ρ`; the part `ν n` next to the complement has no energy
and no height in the limit. `σ` is a sign. -/
structure Approach (A V : Window) (g : PlaneField) (e σ : ℝ)
    (θ : ℕ → LQGMetric.MarkovZB.zsSub (points A)) (μ ν : ℕ → PlaneTest) (ρ : PlaneTest) : Prop where
  supp_mu : ∀ n, tsupport (μ n) ⊆ points A
  supp_nu : ∀ n, tsupport (ν n) ⊆ points A
  supp_rho : tsupport ρ ⊆ points A
  mu_nonneg : ∀ n z, 0 ≤ μ n z
  split : ∀ n, lap (θ n) = μ n - ν n + ρ
  zero : ∀ n, g (lap (θ n)) = 0
  energy : Tendsto (fun n => greenCov (points A) (ν n) (ν n)) atTop (𝓝 0)
  height : Tendsto (fun n => σ * (e * mass (ν n) - g (ν n))) atTop (𝓝 0)
  reaches : Reaches A V θ

end CriticalFK.P1246
