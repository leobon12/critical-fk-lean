import CriticalFK.P1078Bounded
import CriticalFK.P1165Split

/-! P1165: the character of the whole field against a bounded weight which depends only on the
generations up to a fixed depth. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1165
open S10 P201 P203

/-- Equal integrals on all events give equal integrals against all bounded weights. -/
theorem integral_weight {Ω : Type} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℂ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hgm : StronglyMeasurable[m] g)
    (he : ∀ E : Set Ω, MeasurableSet[m] E → (∫ x in E, f x ∂μ) = ∫ x in E, g x ∂μ)
    {G : Ω → ℂ} (hG : StronglyMeasurable[m] G) {C : ℝ} (hC : ∀ x, ‖G x‖ ≤ C) :
    ∫ x, G x * f x ∂μ = ∫ x, G x * g x ∂μ := by
  have h1 : g =ᵐ[μ] μ[f | m] := ae_eq_condExp_of_forall_setIntegral_eq hm hf
    (fun _ _ _ => hg.integrableOn) (fun s hs _ => (he s hs).symm) hgm.aestronglyMeasurable
  have hGf : Integrable (fun x => G x * f x) μ :=
    hf.bdd_mul (hG.mono hm).aestronglyMeasurable (ae_of_all _ hC)
  have h2 := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hG hGf hf
  rw [← integral_condExp hm (f := fun x => G x * f x)]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with x h3 h4
  rw [h3]
  exact h4

/-- The generations up to depth `n` are visible at depth `n`. -/
theorem measurable_layer_past (U : Window) (c : ℝ) {m n : ℕ} (hm : m ≤ n) :
    Measurable[P1013.generationPast U c n] (generationLayer U c m) := by
  rw [measurable_iff_comap_le]
  exact le_iSup (fun k : {k : ℕ // k ≤ n} =>
    MeasurableSpace.comap (generationLayer U c k) inferInstance) ⟨m, hm⟩

theorem past_le (hF : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) (n : ℕ) :
    P1013.generationPast U c n ≤ (inferInstance : MeasurableSpace (Fld U)) :=
  iSup_le fun m => (generationLayer_reveals hF hU c m).meas.comap_le

/-- **The character of the field against a weight of the past.** -/
theorem weighted_fresh (hF : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) (n : ℕ)
    {G : Fld U → ℂ} (hG : Measurable[P1013.generationPast U c n] G) {C : ℝ}
    (hC : ∀ h, ‖G h‖ ≤ C) (φ : Test U) :
    ∫ h, G h * cis (h φ) ∂gffLaw U (fun _ => c) =
      ∫ h, G h * layerChar U φ (generationLayer U c n h) ∂gffLaw U (fun _ => c) := by
  letI := gff_prob hU.2 c
  have hm := past_le hF hU c n
  have hgm : Measurable[P1013.generationPast U c n]
      (fun h => layerChar U φ (generationLayer U c n h)) :=
    (measurable_layerChar hU.2 φ).comp (measurable_layer_past U c le_rfl)
  refine integral_weight hm ?_ ?_ (Measurable.stronglyMeasurable hgm)
    (fun E hE => P1078.bounded_fresh hF hU c n E hE φ) (Measurable.stronglyMeasurable hG) hC
  · exact Integrable.of_bound (Lib.N27_1Fin.cis_cont.measurable.comp
      (LQGMetric.measurable_distOn_apply φ)).aestronglyMeasurable 1
      (ae_of_all _ fun h => (Lib.N27_1Fin.norm_cis_one _).le)
  · exact Integrable.of_bound (hgm.mono hm le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun h => norm_layerChar_le hU.2 φ _)

end CriticalFK.P1165
