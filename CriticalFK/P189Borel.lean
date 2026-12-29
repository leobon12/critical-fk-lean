import CriticalFK.S08DefsCuts
import CriticalFK.P11MeasurableScalar
import CriticalFK.ST3Joint
import InteractingSLE.Spec.Exist.Param12LimitGiry
import LQGMetric.Field.StandardBorelDistOn
import LQGMetric.Prob.PolishContinuousMap

/-! P189: the space of cut records is standard Borel, and a reading which is almost surely
a function of an observation is a Borel function of it. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P189

section Finite
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]

/-- Mass and shape of a finite measure. -/
def massShape (μ : FiniteMeasure X) : ℝ≥0 × ProbabilityMeasure X := (μ.mass, μ.normalize)

omit [StandardBorelSpace X] [Nonempty X] in
theorem measurable_mass : Measurable (fun μ : FiniteMeasure X => μ.mass) :=
  ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe).ennreal_toNNReal

theorem finite_standard : StandardBorelSpace (FiniteMeasure X) := by
  have : StandardBorelSpace (ProbabilityMeasure X) := InteractingSLE.Exist.Param12.ProbabilityMeasure.standardBorelSpace
  let S : Set (ℝ≥0 × ProbabilityMeasure X) := {p | p.1 = 0 → p.2 = (0 : FiniteMeasure X).normalize}
  let toF : ℝ≥0 × ProbabilityMeasure X → FiniteMeasure X := fun p => p.1 • p.2.toFiniteMeasure
  have mF : Measurable toF := by
    refine Measurable.subtype_mk (f := fun p : ℝ≥0 × ProbabilityMeasure X => (p.1 : ℝ≥0∞) • (p.2 : Measure X)) ?_
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact measurable_fst.coe_nnreal_ennreal.mul ((Measure.measurable_coe hA).comp (measurable_subtype_coe.comp measurable_snd))
  have hS : MeasurableSet S := by
    have e : S = {p | p.1 = 0}ᶜ ∪ {p | p.2 = (0 : FiniteMeasure X).normalize} := by
      ext p; simp only [S, mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    rw [e]
    exact (measurable_fst (measurableSet_singleton _)).compl.union (measurable_snd (measurableSet_singleton _))
  have h1 : ∀ μ : FiniteMeasure X, toF (μ.mass, μ.normalize) = μ := fun μ => (μ.self_eq_mass_smul_normalize).symm
  have := hS.standardBorel
  let e : S ≃ᵐ FiniteMeasure X :=
    { toFun := fun p => toF p.1
      invFun := fun μ => ⟨(μ.mass, μ.normalize), fun h => by rw [(μ.mass_zero_iff).1 h]⟩
      left_inv := fun ⟨⟨a, p⟩, hp⟩ => by
        apply Subtype.ext
        have hm : (toF (a, p)).mass = a := by
          simp only [toF]
          rw [FiniteMeasure.mass, FiniteMeasure.smul_apply]
          simp
        refine Prod.ext hm ?_
        by_cases ha : a = 0
        · subst ha
          have : toF (0, p) = 0 := zero_smul _ _
          show (toF (0, p)).normalize = p
          rw [this]; exact (hp rfl).symm
        · show (toF (a, p)).normalize = p
          apply Subtype.ext
          have hn : toF (a, p) ≠ 0 := fun h => ha (by rw [← hm, h, FiniteMeasure.zero_mass])
          show ((toF (a, p)).normalize : Measure X) = p
          rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hn, hm]
          show (a⁻¹ : ℝ≥0) • ((a : ℝ≥0) • (p : Measure X)) = p
          rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      right_inv := h1
      measurable_toFun := mF.comp measurable_subtype_coe
      measurable_invFun := by
        refine Measurable.subtype_mk (measurable_mass.prodMk ?_)
        refine Measurable.subtype_mk (f := fun μ : FiniteMeasure X => (μ.normalize : Measure X)) ?_
        have e2 : (fun μ : FiniteMeasure X => (μ.normalize : Measure X)) = fun μ : FiniteMeasure X =>
            if μ.mass = 0 then ((0 : FiniteMeasure X).normalize : Measure X) else (μ.mass)⁻¹ • (μ : Measure X) := by
          funext μ
          split_ifs with h
          · rw [(μ.mass_zero_iff).1 h]
          · exact μ.toMeasure_normalize_eq_of_nonzero (fun h0 => h (by rw [h0, FiniteMeasure.zero_mass]))
        rw [e2]
        refine Measurable.ite (measurable_mass (measurableSet_singleton _)) measurable_const ?_
        refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
        change Measurable fun μ : FiniteMeasure X => ((μ.mass)⁻¹ : ℝ≥0) • (μ : Measure X) A
        simp only [ENNReal.smul_def, smul_eq_mul]
        exact measurable_mass.inv.coe_nnreal_ennreal.mul ((Measure.measurable_coe hA).comp measurable_subtype_coe) }
  exact InteractingSLE.Exist.Param12.standardBorelSpace_of_measurableEmbedding e.symm.measurableEmbedding

end Finite

theorem state_standard : StandardBorelSpace ST2.State := by
  have : PolishSpace ST2.HMinusOne := P11.hMinusOne_polish
  let : MetricSpace ST2.SphereProbability := TopologicalSpace.metrizableSpaceMetric _
  have : PolishSpace ST2.SphereProbability := by infer_instance
  have : PolishSpace ST2.State := inferInstanceAs (PolishSpace (ST2.HMinusOne × ST2.SphereProbability))
  infer_instance

theorem closure_standard : StandardBorelSpace S08.SphereClosureMap := by
  have : PolishSpace S08.SphereClosureMap := LQGMetric.polishSpace_continuousMap _ _
  infer_instance

theorem record_standard : StandardBorelSpace S08.CutRecord := by
  have := state_standard
  have := closure_standard
  have : PolishSpace ST3.LoopCollection := ST3.collection_polish
  have : PolishSpace ST3.Loop := ST3.loop_polish
  have : StandardBorelSpace (FiniteMeasure ℂ) := finite_standard
  have : StandardBorelSpace S04.StripField := LQGMetric.standardBorelSpace_distOn quantumStrip
  have : StandardBorelSpace S04.DiskState := inferInstanceAs (StandardBorelSpace (S04.StripField × FiniteMeasure ℂ × FiniteMeasure ℂ))
  infer_instance

/-- A reading which is almost surely a function of an observation is almost surely a Borel
function of it; the function itself need not be measurable. -/
theorem borel_version {Z X : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace X] [StandardBorelSpace X]
    (J : Measure Z) [SFinite J] {g : Z → X} (hg : Measurable g) {m : Z → ℝ} (hm : Measurable m) {F : X → ℝ}
    (h : ∀ᵐ z ∂J, F (g z) = m z ∧ 0 < m z) :
    ∃ L : X → ℝ, Measurable L ∧ ∀ᵐ x ∂J.map g, F x = L x ∧ 0 < F x := by
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · refine ⟨fun _ => 0, measurable_const, ?_⟩
    rw [Measure.eq_zero_of_isEmpty J, Measure.map_zero]; simp
  let P := J.toFinite
  have hP : J ≪ P := absolutelyContinuous_toFinite J
  have h' : ∀ᵐ z ∂P, F (g z) = m z ∧ 0 < m z := (toFinite_absolutelyContinuous J).ae_le h
  let κ : Kernel X Z := condDistrib id g P
  refine ⟨fun x => (∫⁻ z, ENNReal.ofReal (m z) ∂κ x).toReal,
    (Measurable.lintegral_kernel hm.ennreal_ofReal).ennreal_toReal, ?_⟩
  refine (hP.map hg).ae_le ?_
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h')
  have h1 : ∀ᵐ q ∂((P.map g) ⊗ₘ κ), q.2 ∉ N ∧ q.1 = g q.2 := by
    rw [compProd_map_condDistrib hg.aemeasurable aemeasurable_id]
    refine (ae_map_iff (hg.prodMk measurable_id).aemeasurable
      ((measurable_snd hNm.compl).inter (measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)))).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with z hz using ⟨hz, rfl⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with x hx
  have h2 : ∀ᵐ z ∂κ x, F x = m z ∧ 0 < m z := by
    filter_upwards [hx] with z hz
    have : F (g z) = m z ∧ 0 < m z := by by_contra hc; exact hz.1 (hN hc)
    rwa [hz.2]
  obtain ⟨z, hz⟩ := h2.exists
  have e : ∫⁻ z, ENNReal.ofReal (m z) ∂κ x = ENNReal.ofReal (F x) := by
    rw [lintegral_congr_ae (g := fun _ => ENNReal.ofReal (F x)) (h2.mono fun z hz => by dsimp only; rw [hz.1]),
      lintegral_const, measure_univ, mul_one]
  have hp : 0 < F x := hz.1 ▸ hz.2
  refine ⟨?_, hp⟩
  rw [e, ENNReal.toReal_ofReal hp.le]

end CriticalFK.P189
