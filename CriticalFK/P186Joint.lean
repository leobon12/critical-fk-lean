import CriticalFK.S09StatementsJoint
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! P186: joint convergence of paths and random finite area measures.
The real point is that weakly open sets of finite measures on a compact metric
space are measurable for the evaluation sigma algebra; then dominated convergence. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P186

section Space
variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Integrals against a dense sequence of continuous functions; index `0` is the total mass. -/
def readout (μ : FiniteMeasure Y) : ℝ × (ℕ → ℝ) :=
  ((μ : Measure Y).real univ, fun k => ∫ y, TopologicalSpace.denseSeq C(Y, ℝ) k y ∂(μ : Measure Y))

theorem integrable_cont (m : Measure Y) [IsFiniteMeasure m] (f : C(Y, ℝ)) : Integrable f m :=
  Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖ (ae_of_all _ f.norm_coe_le_norm)

theorem continuous_integral_cont (f : C(Y, ℝ)) :
    Continuous fun μ : FiniteMeasure Y => ∫ y, f y ∂(μ : Measure Y) :=
  continuous_iff_continuousAt.2 fun μ =>
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 (tendsto_id (x := 𝓝 μ))
      (BoundedContinuousFunction.mkOfCompact f)

theorem continuous_readout : Continuous (readout (Y := Y)) := by
  refine Continuous.prodMk ?_ (continuous_pi fun k => continuous_integral_cont _)
  simpa using continuous_integral_cont (Y := Y) 1

theorem isInducing_readout : IsInducing (readout (Y := Y)) := by
  refine isInducing_iff_nhds.2 fun μ => le_antisymm
    (continuous_readout.tendsto μ).le_comap ?_
  have hid : Tendsto (readout (Y := Y)) (comap readout (𝓝 (readout μ))) (𝓝 (readout μ)) :=
    tendsto_comap
  have h1 : Tendsto (fun x : FiniteMeasure Y => (x : Measure Y).real univ)
      (comap readout (𝓝 (readout μ))) (𝓝 ((μ : Measure Y).real univ)) :=
    (continuous_fst.tendsto _).comp hid
  have h2 : ∀ k, Tendsto (fun x : FiniteMeasure Y =>
      ∫ y, TopologicalSpace.denseSeq C(Y, ℝ) k y ∂(x : Measure Y))
      (comap readout (𝓝 (readout μ)))
      (𝓝 (∫ y, TopologicalSpace.denseSeq C(Y, ℝ) k y ∂(μ : Measure Y))) := fun k =>
    (((continuous_apply k).comp continuous_snd).tendsto (readout μ)).comp hid
  refine tendsto_id'.1 ?_
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  set V := (μ : Measure Y).real univ with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  let F : C(Y, ℝ) := f.toContinuousMap
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq C(Y, ℝ)).exists_dist_lt F
    (show 0 < ε / (4 * (V + 1)) by positivity)
  have hclose : ∀ m : FiniteMeasure Y, |∫ y, f y ∂(m : Measure Y) -
      ∫ y, TopologicalSpace.denseSeq C(Y, ℝ) k y ∂(m : Measure Y)| ≤
      ε / (4 * (V + 1)) * (m : Measure Y).real univ := fun m => by
    change |∫ y, F y ∂(m : Measure Y) - _| ≤ _
    rw [← integral_sub (integrable_cont _ F) (integrable_cont _ _), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun y => ?_)
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist y).trans hk.le
  have hs : ∀ v : ℝ, v < V + 1 → ε / (4 * (V + 1)) * v < ε / 4 := fun v hv => by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  filter_upwards [h1.eventually_lt_const (lt_add_one V),
    Metric.tendsto_nhds.1 (h2 k) (ε / 4) (by linarith)] with x hx1 hx2
  have a := (hclose x).trans_lt (hs _ hx1)
  have b := (hclose μ).trans_lt (hs _ (lt_add_one V))
  rw [Real.dist_eq] at hx2 ⊢
  have a' := abs_lt.1 a
  have b' := abs_lt.1 b
  have c' := abs_lt.1 hx2
  simp only [id]
  rw [abs_lt]
  constructor <;> linarith [a'.1, a'.2, b'.1, b'.2, c'.1, c'.2]

theorem secondCountable_finiteMeasure : SecondCountableTopology (FiniteMeasure Y) :=
  isInducing_readout.secondCountableTopology

theorem measurable_integral_cont (f : C(Y, ℝ)) :
    Measurable fun μ : FiniteMeasure Y => ∫ y, f y ∂(μ : Measure Y) := by
  have e : (fun μ : FiniteMeasure Y => ∫ y, f y ∂(μ : Measure Y)) = fun μ : FiniteMeasure Y =>
      (∫⁻ y, ENNReal.ofReal (f y) ∂(μ : Measure Y)).toReal -
      (∫⁻ y, ENNReal.ofReal (-f y) ∂(μ : Measure Y)).toReal := by
    funext μ
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_cont _ f)
  rw [e]
  have hf := f.continuous.measurable
  exact ((Measure.measurable_lintegral hf.ennreal_ofReal).comp measurable_subtype_coe).ennreal_toReal.sub
    ((Measure.measurable_lintegral hf.neg.ennreal_ofReal).comp
      measurable_subtype_coe).ennreal_toReal

theorem measurable_readout : Measurable (readout (Y := Y)) := by
  refine Measurable.prodMk ?_ (measurable_pi_iff.2 fun k => measurable_integral_cont _)
  simpa using measurable_integral_cont (Y := Y) 1

/-- Weakly open sets are measurable for the evaluation sigma algebra. -/
theorem opensMeasurable_finiteMeasure : OpensMeasurableSpace (FiniteMeasure Y) := by
  refine ⟨MeasurableSpace.generateFrom_le fun U hU => ?_⟩
  obtain ⟨V, hV, rfl⟩ := isInducing_readout.isOpen_iff.1 hU
  exact measurable_readout hV.measurableSet

end Space

theorem JointAreaConvergence_of : CriticalFK.S09.JointAreaConvergence := by
  intro Ω E Y _ _ _ _ _ _ _ _ _ Q _ X Z A B hXA hZ hB h
  have := secondCountable_finiteMeasure (Y := Y)
  have := opensMeasurable_finiteMeasure (Y := Y)
  have hn : ∀ n, Measurable fun ω => (X n ω, A n ω) := fun n => (hXA n).1.prodMk (hXA n).2
  have h0 : Measurable fun ω => (Z ω, B ω) := hZ.prodMk hB
  refine ⟨fun n => inferInstance, inferInstance, fun f hf hb => ?_⟩
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have hfm : Measurable f := hf.measurable
  rw [integral_map h0.aemeasurable hfm.aestronglyMeasurable]
  simp_rw [fun n => integral_map (hn n).aemeasurable (hfm.aestronglyMeasurable (μ := Q.map _))]
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => (hfm.comp (hn n)).aestronglyMeasurable) (integrable_const M)
    (fun n => ae_of_all _ fun ω => hM _ (mem_range_self _)) ?_
  filter_upwards [h] with ω hω
  refine (hf.tendsto (Z ω, B ω)).comp (hω.1.prodMk_nhds ?_)
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun g =>
    hω.2.2.2 g g.continuous g.isBounded_range

end CriticalFK.P186
#print axioms CriticalFK.P186.JointAreaConvergence_of
