import CriticalFK.ST2Metric

/-! Corrected chart interface -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.ST2

def ChartAway (f : Sphere ≃ₜ Sphere) (U : Window) : Prop :=
  IsCompact (closure (U : Set ℂ)) ∧ (f ∘ pt) '' closure (U : Set ℂ) ⊆ punctured

structure CompletedMetricRealization (P : Law) (D : DGMetric)
    (M : HMinusOne → SphereDistance) : Prop where
  measurable_metric : Measurable M
  completion : ∀ᵐ s ∂(P : Measure State), CompletionAddsMarks (M s.1)
  intrinsic : ∀ᵐ s ∂(P : Measure State), ∀ x ∈ punctured, ∀ y ∈ punctured,
    ENNReal.ofReal (M s.1 (x, y)) = intrinsicDistance D s.1 x y
  length : ∀ᵐ s ∂(P : Measure State), ∀ x ∈ punctured, ∀ y ∈ punctured,
    intrinsicDistance D s.1 x y = internalDistance (M s.1) punctured x y
  chart_metrics : ∀ (f : Sphere ≃ₜ Sphere), IsMobius f → ∀ U : Window,
    ChartAway f U → ∀ᵐ s ∂(P : Measure State), ∀ u v : U,
      internalDistance (M s.1) ((f ∘ pt) '' (U : Set ℂ)) (f (pt u)) (f (pt v)) =
        dgLocal D U (restrictField U (localField 2 (recoordinate 2 s.1 f))) (u, v)
  local_conformal_rule : ∀ (U V : Window) (ψ : ℂ → ℂ), MoT.ConfOnto ψ V U →
    ChartAway (Homeomorph.refl Sphere) U → IsCompact (closure (V : Set ℂ)) →
    (∃ U' V' : Window, closure (U : Set ℂ) ⊆ (U' : Set ℂ) ∧
      closure (V : Set ℂ) ⊆ (V' : Set ℂ) ∧ MoT.Conf ψ V' U' ∧
      ChartAway (Homeomorph.refl Sphere) U') →
    ∀ᵐ s ∂(P : Measure State), ∀ (u v : V) (hu : ψ u ∈ (U : Set ℂ))
      (hv : ψ v ∈ (U : Set ℂ)),
      dgLocal D V
        (pullAdd V ψ (fun z => 2 * Real.log ‖deriv ψ z‖)
          (restrictField U (localField 2 s.1))) (u, v) =
        dgLocal D U (restrictField U (localField 2 s.1)) (⟨ψ u, hu⟩, ⟨ψ v, hv⟩)
  coordinate_rule : ∀ (f : Sphere ≃ₜ Sphere), IsMobius f →
    ∀ᵐ s ∂(P : Measure State), ∀ x y : Sphere,
      M (recoordinate 2 s.1 f) (x, y) = M s.1 (f x, f y)
  resampled_coordinate_rule : ∀ᵐ sp ∂stateAndMarks P, ∀ x y : Sphere,
    M (resampledState sp.1 sp.2).1 (x, y) =
      M sp.1.1 (normalizingMap sp.2 x, normalizingMap sp.2 y)

end CriticalFK.ST2
