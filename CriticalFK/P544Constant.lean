import CriticalFK.S16StatementsLocality
import IGBlueprint.Lib.N4_1CorrH

/-! The constant-buffer part of L8.8 follows from its zero-buffer part. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P544

theorem measurable_changedFields (f : ℂ → ℝ) : Measurable (S16.changedFields f) :=
  ((IGBlueprint.Lib.N25_2.measurable_add_fld _).comp measurable_fst).prodMk measurable_snd

theorem changedFields_sub_const {f : ℂ → ℝ} (hf : Continuous f) (c : ℝ)
    (F : PlaneField × S10.AuxiliaryField) :
    S16.changedFields (fun z => f z - c) (S16.changedFields (fun _ => c) F) =
      S16.changedFields f F := by
  apply Prod.ext
  · change (F.1 + regular ⊤ (fun _ => c)) + regular ⊤ (fun z => f z - c) =
      F.1 + regular ⊤ f
    rw [add_assoc, add_comm (regular ⊤ (fun _ => c)),
      IGBlueprint.Lib.N4_1.regular_add_sub hf.continuousOn continuousOn_const]
  · rfl

theorem constantBuffer_of_smooth {Ω : Type} [MeasurableSpace Ω] {W : ℕ → Type}
    (E : S16.FieldKernelExperiment Ω W) (hs : S16.SmoothKernelComparison E) :
    S16.ConstantBufferComparison E := by
  intro hp b hb f c hf hbounded hnear P _ hPf hPc
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun z => f z - c) := hf.sub contDiff_const
  have hgb : Bornology.IsBounded (range (fun z => f z - c)) := by
    obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp hbounded
    exact Metric.isBounded_range_iff.mpr ⟨C, fun z w => by simpa using hC z w⟩
  have hgn : S16.ConstantNear (E.protectedSet b) (fun z => f z - c) 0 := by
    obtain ⟨V, hV, hBV, hfV⟩ := hnear
    exact ⟨V, hV, hBV, fun z hz => by simp only [hfV z hz, sub_self]⟩
  have hmap : (P.map (S16.changedFields (fun _ => c))).map
      (S16.changedFields (fun z => f z - c)) = P.map (S16.changedFields f) := by
    rw [Measure.map_map (measurable_changedFields _) (measurable_changedFields _)]
    congr 1
    funext F
    exact changedFields_sub_const hf.continuous c F
  have hae := hs hp b hb _ hg hgb hgn (P.map (S16.changedFields (fun _ => c)))
    hPc (hmap ▸ hPf)
  filter_upwards [ae_of_ae_map (measurable_changedFields (fun _ => c)).aemeasurable hae]
    with F hF
  simpa only [changedFields_sub_const hf.continuous c] using hF

end CriticalFK.P544
