import InteractingSLE.Spec.Exist.Param12LimitGiry
import LQGMetric.Field.StandardBorelDistOn
import CriticalFK.S04DefsLimits

/-! P131: finite measures and disk states form standard Borel spaces. The proof for finite measures is the one of `P189Borel` (mass and shape). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P131.Finite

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


instance : StandardBorelSpace (FiniteMeasure ℂ) := finite_standard

instance : StandardBorelSpace S04.DiskState :=
  have : StandardBorelSpace S04.StripField := LQGMetric.standardBorelSpace_distOn quantumStrip
  inferInstanceAs (StandardBorelSpace (S04.StripField × FiniteMeasure ℂ × FiniteMeasure ℂ))

end CriticalFK.P131.Finite
