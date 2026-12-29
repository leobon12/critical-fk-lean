import CriticalFK.P900Loops
import CriticalFK.P900Metric
import CriticalFK.P502Plan

/-! P900: `P502.Gap5`, a surrounding walk contains a surrounding Jordan curve. -/
noncomputable section
open Set Topology
open scoped Classical ENNReal
namespace CriticalFK.P900
open I01

theorem Gap5_of : P502.Gap5 := by
  intro k x q u g s hu hw
  have hc := P502.liftWalk_continuous x u hu.1
  let Ψ : C(unitInterval, Index (ST4.size k) → ℝ) :=
    ⟨fun t => chart _ (P502.liftWalk x.1.1 u t),
      (chart_continuous _).comp (hc.comp continuous_subtype_val)⟩
  obtain ⟨e, he⟩ := P502.uniformization_homeomorph (ST1.representative x.1.1).1 x.1.2
  have hd : ∀ t, P502.chartEmbedding q (walkDraw x u q t) =
      e (P502.liftWalk x.1.1 u t) := fun t => by
    rw [P502.walkDraw_embedded, dif_pos hu.2, P502.walkPoint_eq, he]
  have hΨ : ∀ a b, Ψ a = Ψ b ↔ walkDraw x u q a = walkDraw x u q b := by
    intro a b
    rw [← (P502.chartEmbedding_open q).injective.eq_iff, hd, hd, e.injective.eq_iff]
    exact walk_chart_eq x.1.1 u a b
  have hfin : eVariationOn Ψ univ < ∞ :=
    (eVariationOn.comp_le_of_monotoneOn (fun t => chart _ (P502.liftWalk x.1.1 u t))
      (t := univ) (Subtype.val : unitInterval → ℝ) (fun _ _ _ _ h => h)
      (fun t _ => t.2)).trans_lt (walk_variation x u hu.1)
  obtain ⟨γ, h1, h2, h3⟩ := circuit_of_surrounds hw Ψ hΨ hfin
  exact ⟨γ, h1, h2, h3⟩

#print axioms Gap5_of
end CriticalFK.P900
