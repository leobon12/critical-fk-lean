import CriticalFK.P474TameCount
import CriticalFK.P474InverseCode

/-! Simultaneous versions of inverse clocks on all tame samples. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474.TameSamples
open S05
variable {X : Type} [MeasurableSpace X] (P : TameSamples X)

theorem complete_aemeasurable (γ : ℝ) (μ : Measure X) [SFinite μ]
    {T : X → ℝ≥0} (hT : Measurable T) :
    AEMeasurable (fun x => completeAt γ (P.disk x) (P.geo x) (T x)) μ := by
  have h := P106.aemeasurable_sInf μ
    (E := fun x s => (T x : ℝ) < P.clock γ (x, s))
    (measurableSet_lt (hT.coe_nnreal_real.comp measurable_fst) (P.clock_meas γ))
  simpa only [completeAt, P.clock_eq] using h

theorem complete_aemeasurable_of_ae (γ : ℝ) (μ : Measure X) [SFinite μ]
    {T : X → ℝ≥0} (hT : AEMeasurable T μ) :
    AEMeasurable (fun x => completeAt γ (P.disk x) (P.geo x) (T x)) μ := by
  refine (P.complete_aemeasurable γ μ hT.measurable_mk).congr ?_
  filter_upwards [hT.ae_eq_mk] with x hx
  rw [hx]

/-- A Borel inverse clock agreeing at every requested time on one full-measure set. -/
theorem complete_version (γ : ℝ) (μ : Measure X) [SFinite μ] :
    ∃ C : X → ℝ≥0 → ℝ≥0, Measurable (Function.uncurry C) ∧
      ∀ᵐ x ∂μ, ∀ t, C x t = completeAt γ (P.disk x) (P.geo x) t := by
  have hm : AEMeasurable (fun x => (duration γ (P.disk x) (P.geo x),
      fun n => completeAt γ (P.disk x) (P.geo x) (rationalTime n))) μ :=
    (P.duration_aemeasurable γ μ).prodMk
      (aemeasurable_pi_iff.2 fun n => P.complete_aemeasurable γ μ measurable_const)
  refine ⟨fun x t => inverseCode (hm.mk _ x) t, ?_, ?_⟩
  · exact inverseCode_measurable.comp
      ((hm.measurable_mk.comp measurable_fst).prodMk measurable_snd)
  · filter_upwards [hm.ae_eq_mk] with x hx t
    rw [← hx, completeAt_code]

end CriticalFK.P474.TameSamples
