import CriticalFK.P02LocalTransfer

/-! The measurable, all-endpoint transfer step used by covariance. Keeping
continuous distance codes here makes equality a measurable event; a raw
uncountable family of entries would not justify that conclusion. -/
noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

/-- Two homogeneous continuous distance outputs agree under every law absolutely
continuous modulo constants, if they agree under the reference law. This applies
with one output transported by a fixed coordinate map once its reference identity
and its measurability have been established. -/
theorem transfer_metric_identity {U V : Window} (ξ : ℝ)
    (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1)
    (F G : Fld U → Distance V) (hF : Measurable F) (hG : Measurable G)
    (hFs : ∀ η c p, F (shift η c) p = ENNReal.ofReal (Real.exp (ξ * c)) * F η p)
    (hGs : ∀ η c p, G (shift η c) p = ENNReal.ofReal (Real.exp (ξ * c)) * G η p)
    {Ω Ω₀ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    (P : Measure Ω) (P₀ : Measure Ω₀) (h : Ω → Fld U) (g : Ω₀ → Fld U)
    (hh : Measurable h) (hg : Measurable g)
    (hac : P.map (moduloConstants U ∘ h) ≪ P₀.map (moduloConstants U ∘ g))
    (he : ∀ᵐ ω ∂P₀, F (g ω) = G (g ω)) :
    ∀ᵐ ω ∂P, ∀ x y : V, F (h ω) (x, y) = G (h ω) (x, y) := by
  have hinv : ∀ η c, F (shift η c) = G (shift η c) ↔ F η = G η := by
    intro η c
    constructor
    · intro heq
      apply ContinuousMap.ext
      intro p
      have hp := congrArg (fun d : Distance V => d p) heq
      rw [hFs, hGs, mul_comm _ (F η p), mul_comm _ (G η p)] at hp
      exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        ENNReal.ofReal_ne_top).mp hp
    · intro heq
      apply ContinuousMap.ext
      intro p
      rw [hFs, hGs, heq]
  have ht := transfer_moduloConstants_event ρ hρ P P₀ h g hh hg hac
    {η | F η = G η} (measurableSet_eq_fun hF hG) hinv he
  filter_upwards [ht] with ω hω x y
  exact congrArg (fun d : Distance V => d (x, y)) hω

end CriticalFK.P02
