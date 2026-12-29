import CriticalFK.P162Discretize
import CriticalFK.P162CauchyLaw

/-! Joint continuity of spatial translation and weak convergence of sampled
Cauchy paths. All topology statements use the vector J1 carrier. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

lemma translateVector_apply (z : ℝ × ℝ) (x : VectorPath) (t : ℝ≥0) :
    translateVector z x t = pairVector z + x t := by
  rw [vector_eq_pair (translateVector z x), translateVector_eval, vector_eq_pair x]
  ext i
  fin_cases i <;> rfl

lemma tendsto_translateVector {ι : Type*} {l : Filter ι}
    {z : ι → ℝ × ℝ} {z₀ : ℝ × ℝ} (hz : Tendsto z l (𝓝 z₀))
    {x : ι → VectorPath} {x₀ : VectorPath} (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => translateVector (z i) (x i)) l (𝓝 (translateVector z₀ x₀)) := by
  rw [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange] at hx ⊢
  intro ε hε T
  have hz' := Metric.tendsto_nhds.mp ((continuous_pairVector.tendsto z₀).comp hz)
    (ε / 2) (half_pos hε)
  filter_upwards [hz', hx (ε / 2) (half_pos hε) T] with i hi ⟨r, hr, hxr⟩
  dsimp only [Function.comp_def] at hi
  refine ⟨r, fun t => (hr t).trans (by linarith), fun t ht => ?_⟩
  simp only [translateVector_apply]
  exact (dist_add_add_le _ _ _ _).trans (by linarith [hxr t ht])

lemma continuous_translateVector :
    Continuous (fun p : (ℝ × ℝ) × VectorPath => translateVector p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact tendsto_translateVector continuous_fst.continuousAt continuous_snd.continuousAt

/-- Bounded continuous tests commute with the almost sure sampling limit. -/
theorem sampled_law_weakLimit {μ : Measure VectorPath} [IsProbabilityMeasure μ]
    {h : ℕ → ℝ≥0} (hp : ∀ n, 0 < h n)
    (hh : Tendsto (fun n => (h n : ℝ)) atTop (𝓝 0))
    {z : ℕ → ℝ × ℝ} {z₀ : ℝ × ℝ} (hz : Tendsto z atTop (𝓝 z₀)) :
    S03.WeakLimit
      (fun n => μ.map (fun x => translateVector (z n) (gridSample (h n) x)))
      (μ.map (translateVector z₀)) := by
  have hm n : Measurable (fun x => translateVector (z n) (gridSample (h n) x)) :=
    (measurable_translateVector _).comp (measurable_gridSample _)
  refine ⟨fun n => ?_, ?_, fun F => ?_⟩
  · infer_instance
  · infer_instance
  · simp only [integral_map (hm _).aemeasurable F.continuous.measurable.aestronglyMeasurable,
      integral_map (measurable_translateVector _).aemeasurable F.continuous.measurable.aestronglyMeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
      (fun n => (F.continuous.measurable.comp (hm n)).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun x => F.norm_coe_le_norm _) ?_
    exact .of_forall fun x => (F.continuous.tendsto _).comp
      (tendsto_translateVector hz (tendsto_gridSample hp hh x))

/-- The sampled limiting process converges to precisely the law in L5.10e. -/
theorem sampled_cauchy_weakLimit {h : ℕ → ℝ≥0} (hp : ∀ n, 0 < h n)
    (hh : Tendsto (fun n => (h n : ℝ)) atTop (𝓝 0))
    {z : ℕ → ℝ × ℝ} {z₀ : ℝ × ℝ} (hz : Tendsto z atTop (𝓝 z₀)) :
    S03.WeakLimit
      (fun n => rawVectorLaw.map (fun x => translateVector (z n) (gridSample (h n) x)))
      (rawLimitLaw z₀) := by
  let _ := rawVector_probability
  exact sampled_law_weakLimit hp hh hz

end CriticalFK.P162
