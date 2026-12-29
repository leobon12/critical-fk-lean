import CriticalFK.P03ChainBridge
import CriticalFK.P03NormalizedSphere

/-! Passing the coherent chart completion to ST2's rational-disk chain. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P03
open ST2 S02

theorem ae_completion_intrinsic
    (h9 : S01.P2_9) (h10 : S02.L2_10)
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (M : HMinusOne → SphereDistance)
    (hM : ∀ᵐ s ∂(Pcrit : Measure State), ExtendsRegular ξ D s.1 (M s.1))
    (hA : ∀ᵐ s ∂(Pcrit : Measure State),
      RegularRulesAgree D s.1 (localMetric ξ D)) :
    ∀ᵐ s ∂(Pcrit : Measure State), ∀ x ∈ ST2.punctured, ∀ y ∈ ST2.punctured,
      ENNReal.ofReal (M s.1 (x, y)) = intrinsicDistance D s.1 x y := by
  have hp := (h10.2 ξ D hD).1.pasting (Pcrit : Measure State)
    S01.sampledPlaneWindow _ (P46.sampledPlane_locallyAC h10 h9)
  filter_upwards [hM, hA, hp] with s hm ha hp x hx y hy
  obtain ⟨u, rfl⟩ := regular_chart_surjective ⟨x, hx⟩
  obtain ⟨v, rfl⟩ := regular_chart_surjective ⟨y, hy⟩
  rw [intrinsicDistance_eq_regular_chain ha u v]
  exact (hm.2 u v).trans (hp u v)

theorem ae_completion_intrinsic_length
    (h9 : S01.P2_9) (h10 : S02.L2_10)
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (M : HMinusOne → SphereDistance)
    (hM : ∀ᵐ s ∂(Pcrit : Measure State), ExtendsRegular ξ D s.1 (M s.1))
    (hA : ∀ᵐ s ∂(Pcrit : Measure State),
      RegularRulesAgree D s.1 (localMetric ξ D)) :
    ∀ᵐ s ∂(Pcrit : Measure State), ∀ x ∈ ST2.punctured, ∀ y ∈ ST2.punctured,
      intrinsicDistance D s.1 x y = ST2.internalDistance (M s.1) ST2.punctured x y := by
  filter_upwards [ae_completion_intrinsic h9 h10 ξ D hD M hM hA,
    ae_regular_completion_length h9 h10 ξ D hD M hM] with s hi hl x hx y hy
  exact (hi x hx y hy).symm.trans (hl.1 x hx y hy).symm

end CriticalFK.P03
