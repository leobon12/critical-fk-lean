import CriticalFK.ST2Coordinates
import CriticalFK.P11SphereBasic
import CriticalFK.P11SamplingKernel

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P11
open ST2

theorem map_pt_no_atoms {μ : Measure ℂ} (hμ : ∀ z, μ {z} = 0) :
    ∀ x : Sphere, μ.map pt {x} = 0 := by
  intro x
  rw [Measure.map_apply measurable_pt (measurableSet_singleton x)]
  by_cases hx : ∃ z, pt z = x
  · obtain ⟨z, rfl⟩ := hx
    have he : pt ⁻¹' ({pt z} : Set Sphere) = {z} := by
      ext w
      exact OnePoint.coe_injective.eq_iff
    rw [he, hμ]
  · have he : pt ⁻¹' ({x} : Set Sphere) = ∅ := by
      ext z
      exact iff_false_intro (fun hz => hx ⟨z, hz⟩)
    rw [he, measure_empty]

theorem threeMarks_probability (μ : Measure Sphere) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (threeAreaMarks μ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_triple.aemeasurable).2 inferInstance

theorem threeMarks_distinct (μ : Measure Sphere) [IsProbabilityMeasure μ]
    (hμ : ∀ x, μ {x} = 0) : ∀ᵐ p ∂threeAreaMarks μ, DistinctMarks p := by
  have hne (x : Sphere) : ∀ᵐ y ∂μ, x ≠ y := by
    have he : {y : Sphere | ¬ x ≠ y} = {x} := by ext y; simp [eq_comm]
    rw [ae_iff, he]
    exact hμ x
  have hp : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
      (Eventually.of_forall hne)
  have ha : ∀ᵐ p ∂μ.prod (μ.prod μ),
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 := by
    apply (Measure.ae_prod_iff_ae_ae (by measurability)).2
    apply Eventually.of_forall
    intro x
    exact (Measure.quasiMeasurePreserving_fst.ae (hne x)).and
      ((Measure.quasiMeasurePreserving_snd.ae (hne x)).and hp)
  apply MoT.S15O3.ae_map_law measurable_triple.aemeasurable
  filter_upwards [ha] with p hp
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem sampling_probability (γ : ℝ) {P : Measure PlaneField} [IsProbabilityMeasure P]
    (harea : ∀ᵐ h ∂P, (MoT.planeArea γ h).map pt univ = 1) :
    IsProbabilityMeasure (P.bind fun h =>
      (threeAreaMarks ((MoT.planeArea γ h).map pt)).map (fun p => (h, p))) := by
  apply isProbabilityMeasure_bind (marks_kernel_measurable γ).aemeasurable
  filter_upwards [harea] with h hh
  have : IsProbabilityMeasure ((MoT.planeArea γ h).map pt) := ⟨hh⟩
  have := threeMarks_probability ((MoT.planeArea γ h).map pt)
  exact (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2 this

theorem sampling_fst (γ : ℝ) {P : Measure PlaneField}
    (harea : ∀ᵐ h ∂P, (MoT.planeArea γ h).map pt univ = 1) :
    (P.bind fun h => (threeAreaMarks ((MoT.planeArea γ h).map pt)).map
      (fun p => (h, p))).map Prod.fst = P := by
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply measurable_fst hE]
  rw [Measure.bind_apply (measurable_fst hE) (by exact (marks_kernel_measurable γ).aemeasurable)]
  calc
    _ = ∫⁻ h, E.indicator (fun _ => (1 : ℝ≥0∞)) h ∂P := by
      apply lintegral_congr_ae
      filter_upwards [harea] with h hh
      have : IsProbabilityMeasure ((MoT.planeArea γ h).map pt) := ⟨hh⟩
      have := threeMarks_probability ((MoT.planeArea γ h).map pt)
      rw [Measure.map_apply measurable_prodMk_left (measurable_fst hE)]
      by_cases hmem : h ∈ E
      · have hpre : (fun p : Fin 3 → Sphere => (h, p)) ⁻¹' (Prod.fst ⁻¹' E) = univ := by
          ext p; simp [hmem]
        rw [hpre, measure_univ, indicator_of_mem hmem]
      · have hpre : (fun p : Fin 3 → Sphere => (h, p)) ⁻¹' (Prod.fst ⁻¹' E) = ∅ := by
          ext p; simp [hmem]
        rw [hpre, measure_empty, indicator_of_notMem hmem]
    _ = _ := by simp only [lintegral_indicator hE, lintegral_one, Measure.restrict_apply_univ]

theorem ae_bind_of_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {K : X → Measure Y} (hK : AEMeasurable K P)
    {R : Y → Prop} (hR : MeasurableSet {y | R y})
    (hr : ∀ᵐ x ∂P, ∀ᵐ y ∂K x, R y) : ∀ᵐ y ∂P.bind K, R y := by
  rw [ae_iff]
  change (P.bind K) {y | R y}ᶜ = 0
  rw [Measure.bind_apply hR.compl hK]
  exact (lintegral_congr_ae (hr.mono fun x hx => hx)).trans (by simp)

theorem measurableSet_distinct : MeasurableSet {p : Fin 3 → Sphere | DistinctMarks p} := by
  change MeasurableSet {p : Fin 3 → Sphere | ∀ i j, p i = p j → i = j}
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  simp only [imp_iff_not_or, ofPred_or]
  change MeasurableSet ({p : Fin 3 → Sphere | p i = p j}ᶜ ∪ {p : Fin 3 → Sphere | i = j})
  exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl.union
    (MeasurableSet.const _)

theorem sampling_distinct (γ : ℝ) {P : Measure PlaneField}
    (harea : ∀ᵐ h ∂P, (MoT.planeArea γ h).map pt univ = 1)
    (hatom : ∀ᵐ h ∂P, ∀ x : Sphere, (MoT.planeArea γ h).map pt {x} = 0) :
    ∀ᵐ s ∂P.bind (fun h => (threeAreaMarks ((MoT.planeArea γ h).map pt)).map
      (fun p => (h, p))), DistinctMarks s.2 := by
  apply ae_bind_of_measurable (marks_kernel_measurable γ).aemeasurable
    (measurable_snd measurableSet_distinct)
  filter_upwards [harea, hatom] with h ha hn
  have : IsProbabilityMeasure ((MoT.planeArea γ h).map pt) := ⟨ha⟩
  have := threeMarks_probability ((MoT.planeArea γ h).map pt)
  apply MoT.S15O3.ae_map_law measurable_prodMk_left.aemeasurable
  exact threeMarks_distinct _ hn

end CriticalFK.P11
