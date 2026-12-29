import CriticalFK.P49ThreeMarks
import CriticalFK.P11SampleFacts
import CriticalFK.P48SamplingBase

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P49
open ST2 S01

local instance TripleLawInstance1 : MetricSpace Sphere := IGBlueprint.Lib.CurveBorel.sphMetric
local instance TripleLawInstance2 : SecondCountableTopology Sphere :=
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

theorem threeAreaMarks_eq_pi (μ : Measure Sphere) [SigmaFinite μ] :
    threeAreaMarks μ = iidSamples 3 μ := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [threeAreaMarks, Measure.map_apply P11.measurable_triple
    (MeasurableSet.univ_pi hs)]
  have he : (fun p : Sphere × (Sphere × Sphere) =>
      (![p.1, p.2.1, p.2.2] : Fin 3 → Sphere)) ⁻¹' (Set.pi univ s) =
      (s 0) ×ˢ ((s 1) ×ˢ (s 2)) := by
    ext p
    simp [Set.mem_pi, Fin.forall_fin_succ]
  rw [he, Measure.prod_prod, Measure.prod_prod]
  simp [Fin.prod_univ_succ, mul_assoc]

theorem threeAreaMarks_avoid (μ : Measure Sphere) [IsProbabilityMeasure μ]
    (N : Set Sphere) (hN : μ N = 0) :
    ∀ᵐ p ∂threeAreaMarks μ, ∀ i, p i ∉ N := by
  rw [threeAreaMarks_eq_pi]
  exact P48.iidSamples_avoid μ 3 N hN

theorem tripleSampleKernel_measurable_of (h : S01.E2_5) :
    Measurable (fun ω : ShapeSample =>
      (threeAreaMarks ((normalizedCylinderArea ω).map pt)).map (fun p => (ω, p))) := by
  let κ : Kernel ShapeSample ℂ := ⟨normalizedCylinderArea, h.2.1⟩
  let : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun ω => by
    have := normalizedCylinderArea_finite ω
    change normalizedCylinderArea ω univ ≤ 1
    rcases eq_zero_or_isProbabilityMeasure (normalizedCylinderArea ω) with he | hp
    · simp [he]
    · let := hp
      simp⟩
  let τ := κ.map pt
  let σ := (τ ×ₖ (τ ×ₖ τ)).map (fun p => ![p.1, p.2.1, p.2.2])
  have hm := ((Kernel.deterministic (id : ShapeSample → ShapeSample) measurable_id)
    ×ₖ σ).measurable
  convert hm using 1
  funext ω
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod]
  congr 1
  simp only [σ, τ, Kernel.map_apply _ P11.measurable_triple, Kernel.prod_apply,
    Kernel.map_apply _ measurable_pt]
  rfl

theorem tripleSampleLaw_probability_of (h : S01.E2_5) :
    IsProbabilityMeasure tripleSampleLaw := by
  apply isProbabilityMeasure_bind (tripleSampleKernel_measurable_of h).aemeasurable
  filter_upwards [h.2.2] with ω hω
  have := hω.2.2.1
  have : IsProbabilityMeasure ((normalizedCylinderArea ω).map pt) :=
    (Measure.isProbabilityMeasure_map_iff measurable_pt.aemeasurable).2 inferInstance
  have := threeAreaMarks_probability ((normalizedCylinderArea ω).map pt)
  exact (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2
    inferInstance

theorem tripleSampleLaw_marks_of (h : S01.E2_5) :
    ∀ᵐ x ∂tripleSampleLaw, DistinctMarks x.2 ∧
      ∀ i, x.2 i ≠ pt 0 ∧ x.2 i ≠ pole := by
  have hf : MeasurableSet {x : ShapeSample × (Fin 3 → Sphere) |
      ∀ i, x.2 i ≠ pt 0 ∧ x.2 i ≠ pole} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        ((measurableSet_singleton (pt 0)).preimage
          ((measurable_pi_apply i).comp measurable_snd)).compl.inter
        ((measurableSet_singleton pole).preimage
          ((measurable_pi_apply i).comp measurable_snd)).compl
  have hd : MeasurableSet {x : ShapeSample × (Fin 3 → Sphere) |
      DistinctMarks x.2} := measurable_snd measurableSet_distinct
  have hm : MeasurableSet {x : ShapeSample × (Fin 3 → Sphere) |
      DistinctMarks x.2 ∧ ∀ i, x.2 i ≠ pt 0 ∧ x.2 i ≠ pole} := hd.inter hf
  apply ae_bind_of_measurable (tripleSampleKernel_measurable_of h).aemeasurable hm
  filter_upwards [h.2.2] with ω hω
  have := hω.2.2.1
  have : IsProbabilityMeasure ((normalizedCylinderArea ω).map pt) :=
    (Measure.isProbabilityMeasure_map_iff measurable_pt.aemeasurable).2 inferInstance
  apply (ae_map_iff measurable_prodMk_left.aemeasurable hm).mpr
  have hd := threeAreaMarks_distinct ((normalizedCylinderArea ω).map pt)
    (P11.map_pt_no_atoms hω.2.2.2.1.2.1)
  have h0 := threeAreaMarks_avoid ((normalizedCylinderArea ω).map pt) {pt 0}
    hω.2.2.2.2.1
  have hi := threeAreaMarks_avoid ((normalizedCylinderArea ω).map pt) {pole}
    hω.2.2.2.2.2
  filter_upwards [hd, h0, hi] with p hd h0 hi
  exact ⟨hd, fun i => ⟨h0 i, hi i⟩⟩

end CriticalFK.P49
