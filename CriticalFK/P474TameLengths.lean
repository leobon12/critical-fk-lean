import CriticalFK.P474TameInverse
import CriticalFK.P474TameSplits
import CriticalFK.P474AEPath

noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474.TameSamples
open S05
variable {X : Type} [MeasurableSpace X] (P : TameSamples X)

theorem rawSplit_version (hc : ∀ x, Continuous (P.geo x).driver) (γ : ℝ) (μ : Measure X) [SFinite μ] :
    ∃ F : X → ℝ≥0 → Split, Measurable (Function.uncurry F) ∧
      ∀ᵐ x ∂μ, F x = P475.rawSplit γ (P.disk x) (P.geo x) := by
  obtain ⟨C, hC, heC⟩ := P.complete_version γ μ
  have hζ := P.duration_aemeasurable γ μ
  let Q : TameSamples (X × ℝ≥0) := {
    disk := fun p => P.disk p.1
    geo := fun p => P.geo p.1
    disk_meas := P.disk_meas.comp measurable_fst
    geo_meas := P.geo_meas.comp measurable_fst
    marks := fun p => P.marks p.1
    tame := fun p => P.tame p.1 }
  let F : X → ℝ≥0 → ℝ × ℝ := fun x t =>
    if (t : ℝ≥0∞) < hζ.mk _ x then splitAt γ (P.disk x) (P.geo x) (C x t) else 0
  have hF : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_snd.coe_nnreal_ennreal
      (hζ.measurable_mk.comp measurable_fst)) (Q.splitAt_meas (fun p => hc p.1) γ hC) measurable_const
  refine ⟨F, hF, ?_⟩
  filter_upwards [heC, hζ.ae_eq_mk] with x hx hζx
  funext t
  simp only [F, P475.rawSplit, ← hζx, hx t]

theorem pathReadout_aemeasurable (hc : ∀ x, Continuous (P.geo x).driver) (γ : ℝ) (μ : Measure X) [SFinite μ] :
    AEMeasurable (fun x => P475.pathReadout γ (P.disk x) (P.geo x)) μ := by
  obtain ⟨F, hF, heF⟩ := P.rawSplit_version hc γ μ
  apply (aemeasurable_aePath μ hF).congr
  filter_upwards [heF] with x hx
  change aePath (F x) = aePath (P475.rawSplit γ (P.disk x) (P.geo x))
  rw [hx]

theorem lengthReadout_two_aemeasurable (hc : ∀ x, Continuous (P.geo x).driver)
    (lengthReadout_two : ∀ d g, lengthReadout 2 d g = P475.pathReadout 2 d g)
    (μ : Measure X) [SFinite μ] :
    AEMeasurable (fun x => lengthReadout 2 (P.disk x) (P.geo x)) μ := by
  simpa only [lengthReadout_two] using P.pathReadout_aemeasurable hc 2 μ

end CriticalFK.P474.TameSamples
