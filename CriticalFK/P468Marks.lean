import CriticalFK.P468Circle
import CriticalFK.P430Int
import CriticalFK.S44StatementsNest

/-! P468: either mark of the prescribed-split law is a boundary-length root. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical

namespace CriticalFK.P468
open S04 P91

theorem sampled_shift {γ s : ℝ} (hs : 0 < s)
    (H : ∀ᵐ d ∂diskLaw γ s, CircleLength d.2.2 s) (t : ℝ) :
    (sampledRootLaw γ s).map (fun d => (d.1, boundaryLabel d.1.2.2 d.2 t)) =
      sampledRootLaw γ s := by
  have hm : Measurable (fun d : RootedState => (d.1, boundaryLabel d.1.2.2 d.2 t)) :=
    measurable_fst.prodMk (measurable_mark t).snd
  ext B hB
  rw [Measure.map_apply hm hB, sampled_eq, graph_apply _ (hm hB), graph_apply _ hB]
  refine lintegral_congr_ae (H.mono fun d hd => ?_)
  have he := congrArg (fun μ : Measure ℂ => μ (Prod.mk d ⁻¹' B)) (map_label_root hs hd t)
  rw [Measure.map_apply (measurable_label_root _ t) (measurable_prodMk_left hB)] at he
  exact he

theorem prescribed_target {γ s : ℝ} (hs : 0 < s)
    (H : ∀ᵐ d ∂diskLaw γ s, CircleLength d.2.2 s) (t : ℝ) :
    (prescribedTargetLaw γ s t).map (fun d => (d.1.1, d.2)) = sampledRootLaw γ s := by
  rw [prescribedTargetLaw, Measure.map_map (measurable_fst.fst.prodMk measurable_snd)
    (measurable_mark t)]
  exact sampled_shift hs H t

theorem J_target (p : ℝ × ℝ) (hp : p ∈ F04.positiveQuadrant) :
    (S05.J 2 p).map (fun d => (d.1.1, d.2)) = S05.K 2 (p.1 + p.2) := by
  have hs : 0 < p.1 + p.2 := add_pos hp.1 hp.2
  exact prescribed_target hs ((P430.disk_limit _ hs).2.1.mono fun d hd => hd.1) _

theorem J_target_lintegral (p : ℝ × ℝ) (hp : p ∈ F04.positiveQuadrant)
    {f : S05.D → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ d, f (d.1.1, d.2) ∂S05.J 2 p = ∫⁻ d, f d ∂S05.K 2 (p.1 + p.2) := by
  rw [← J_target p hp, lintegral_map hf (measurable_fst.fst.prodMk measurable_snd)]

end CriticalFK.P468

#print axioms CriticalFK.P468.J_target_lintegral
