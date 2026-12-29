import CriticalFK.P461Good
import CriticalFK.P461Land
import IGBlueprint.Lib.N78_RingMap

/-! P461, part 14: a chart of a piece of the trunk, and the loops inside the piece in this chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal
open QuantumZipper (H Hbar)
open InteractingSLE InteractingSLE.YuanCharacterisation
namespace CriticalFK.P461
open S05 S44

/-- `Q : ℍ → A` is a chart of the piece `A` of the trunk, with its boundary values: the ray `τ x > 0` runs along the trunk (`τ = ±1`), outwards,
the other ray along the real line. -/
structure Chrt (h : IGBlueprint.HField) (A : Set ℂ) (Q : ℂ → ℂ) (u : ℝ → ℝ≥0) (τ : ℝ) : Prop where
  sgn : τ = 1 ∨ τ = -1
  cont : ContinuousOn Q Hbar
  diff : DifferentiableOn ℂ Q H
  inj : InjOn Q H
  img : Q '' H = A
  bdry : ∀ x : ℂ, x.im = 0 → Q x ∉ A
  openA : IsOpen A
  subH : A ⊆ H
  free : ∀ v, trunkAt h v ∉ A
  comp : ∀ N : Set ℂ, IsPreconnected N → N ⊆ H → (∀ v, trunkAt h v ∉ N) → (N ∩ A).Nonempty → N ⊆ A
  ray : ∀ x : ℝ, 0 < τ * x → Q x = trunkAt h (u x)
  mono : ∀ x y : ℝ, 0 < τ * x → 0 < τ * y → τ * x < τ * y → u x < u y
  ucont : ContinuousOn u {x | 0 < τ * x}
  other : ∀ x : ℝ, τ * x ≤ 0 → (Q x).im = 0
  bdd : ∀ z ∈ H, ∃ δ > 0, ∃ R : ℝ, ∀ w ∈ Hbar, dist (Q w) z < δ → ‖w‖ ≤ R

namespace Chrt
variable {h : IGBlueprint.HField} {A : Set ℂ} {Q : ℂ → ℂ} {u : ℝ → ℝ≥0} {τ : ℝ} (C : Chrt h A Q u τ)
include C

theorem bdry' (x : ℂ) (hx : x.im = 0) : Q x ∉ Q '' H := C.img ▸ C.bdry x hx

theorem mem_H {w : ℂ} (hw : w ∈ Hbar) (hA : Q w ∈ A) : w ∈ H := by
  by_contra h0
  exact C.bdry w (le_antisymm (not_lt.1 h0) hw) hA

theorem land {z : ℂ} (hz : z ∈ H) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ N ⊆ Hbar, IsPreconnected N → (∀ w ∈ N, dist (Q w) z < δ) → ∀ a ∈ N, ∀ b ∈ N, dist a b ≤ ε := by
  obtain ⟨δ, hδ, R, hR⟩ := C.bdd z hz
  exact landing C.diff C.cont C.inj C.bdry' hδ hR hε

/-- **A Jordan domain inside the piece, with its boundary in the open half-plane, in the chart.** -/
theorem lift {U : Set ℂ} {φ : ℂ → ℂ} (J : Jor U φ) (hU : U ⊆ A) (hcl : closure U ⊆ H) : ∃ ψ : ℂ → ℂ, ContinuousOn ψ (closedBall 0 1) ∧
    MapsTo ψ (closedBall 0 1) Hbar ∧ (∀ ζ ∈ closedBall (0 : ℂ) 1, Q (ψ ζ) = φ ζ) ∧ DifferentiableOn ℂ ψ (ball 0 1) := by
  have hcb : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hφA : ∀ ζ ∈ ball (0 : ℂ) 1, φ ζ ∈ Q '' H := fun ζ hζ => C.img ▸ hU (J.img ▸ mem_image_of_mem φ hζ)
  set ψ0 : ℂ → ℂ := fun ζ => Function.invFunOn Q H (φ ζ) with hψ0
  have h1 : ∀ ζ ∈ ball (0 : ℂ) 1, ψ0 ζ ∈ H ∧ Q (ψ0 ζ) = φ ζ := fun ζ hζ =>
    ⟨Function.invFunOn_mem (hφA ζ hζ), Function.invFunOn_eq (hφA ζ hζ)⟩
  have hd : DifferentiableOn ℂ ψ0 (ball 0 1) :=
    (IGBlueprint.Lib.N78_RingMap.differentiableOn_invFunOn QuantumZipper.isOpen_H C.diff C.inj).comp J.diff hφA
  have hlim : ∀ ζ ∈ closedBall (0 : ℂ) 1, ∃ y ∈ Hbar, Q y = φ ζ ∧ Tendsto ψ0 (𝓝[ball 0 1] ζ) (𝓝 y) := fun ζ hζ => by
    have hne : NeBot (𝓝[ball (0 : ℂ) 1] ζ) := mem_closure_iff_nhdsWithin_neBot.1 (hcb ▸ hζ)
    have hz : φ ζ ∈ H := hcl (J.closure_eq ▸ mem_image_of_mem φ hζ)
    obtain ⟨δ, hδ, R, hR⟩ := C.bdd _ hz
    have ht : Tendsto (fun w => Q (ψ0 w)) (𝓝[ball 0 1] ζ) (𝓝 (φ ζ)) := by
      refine Tendsto.congr' ?_ ((J.cont ζ hζ).mono ball_subset_closedBall)
      filter_upwards [self_mem_nhdsWithin] with w hw using (h1 w hw).2.symm
    refine exists_tendsto_of_tendsto_comp_filter (R := R) C.diff C.cont C.inj C.bdry' (fun V hV => ?_) ?_ ?_ ht
    · obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhdsWithin_iff.1 hV
      exact ⟨ball ζ ρ ∩ ball 0 1, inter_comm (ball (0 : ℂ) 1) _ ▸ inter_mem_nhdsWithin _ (ball_mem_nhds _ hρ), hρV,
        ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected, hd.continuousOn.mono inter_subset_right⟩
    · filter_upwards [self_mem_nhdsWithin] with w hw using QuantumZipper.H_subset_Hbar (h1 w hw).1
    · filter_upwards [self_mem_nhdsWithin, ht (ball_mem_nhds _ hδ)] with w hw hw2
      exact hR _ (QuantumZipper.H_subset_Hbar (h1 w hw).1) hw2
  have he : EqOn (extendFrom (ball 0 1) ψ0) ψ0 (ball 0 1) := extendFrom_extends hd.continuousOn
  have hval : ∀ ζ ∈ closedBall (0 : ℂ) 1, extendFrom (ball 0 1) ψ0 ζ ∈ Hbar ∧ Q (extendFrom (ball 0 1) ψ0 ζ) = φ ζ := fun ζ hζ => by
    obtain ⟨y, hy, hQ, ht⟩ := hlim ζ hζ
    rw [extendFrom_eq (hcb ▸ hζ) ht]
    exact ⟨hy, hQ⟩
  refine ⟨extendFrom (ball 0 1) ψ0, continuousOn_extendFrom hcb.ge fun ζ hζ => ?_, fun ζ hζ => (hval ζ hζ).1, fun ζ hζ => (hval ζ hζ).2, hd.congr he⟩
  obtain ⟨y, -, -, ht⟩ := hlim ζ hζ
  exact ⟨y, ht⟩

end Chrt
end CriticalFK.P461
