import CriticalFK.P421UniformIntegrability
import CriticalFK.P421PathBounds
import LQGMetric.Prob.Skorokhod

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.P421

/-- Reverse Fatou for weakly convergent laws, using a higher moment and a
pathwise upper comparison on every convergent sequence. -/
theorem weak_lintegral_upper {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : ℕ → Measure E} {ν : Measure E}
    (hp : ∀ n, IsProbabilityMeasure (μ n)) [IsProbabilityMeasure ν]
    (hw : S03.WeakLimit μ ν) {f g : E → ℝ≥0∞} {M : E → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hM : Measurable M)
    (h0 : ∀ x, 0 ≤ M x) {θ α K : ℝ} (hθ : 0 ≤ θ) (hα : θ < α)
    (hK : 0 < K) (hbound : ∀ x, f x ≤ ENNReal.ofReal (1+(M x)^θ))
    (hmoment : ∀ n, ∫⁻ x, ENNReal.ofReal (1+(M x)^α) ∂μ n ≤ ENNReal.ofReal K)
    (hpath : ∀ (z : ℕ → E) (x : E), Tendsto z atTop (𝓝 x) →
      ∀ᶠ n in atTop, f (z n) ≤ g x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∫⁻ x, f x ∂μ n ≤ (∫⁻ x, g x ∂ν) + ENNReal.ofReal ε := by
  let mp : ℕ → ProbabilityMeasure E := fun n => ⟨μ n, hp n⟩
  let vp : ProbabilityMeasure E := ⟨ν, inferInstance⟩
  have hw' : Tendsto mp atTop (𝓝 vp) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hw.2.2
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  obtain ⟨D⟩ := LQGMetric.exists_skData hw'
  have hE : D.prob (D.good ∩ D.badᶜ)ᶜ = 0 := by
    rw [compl_inter, compl_compl]
    exact measure_union_null D.prob_good_compl D.prob_bad
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null hE
  let Pr := D.prob
  let Z : LQGMetric.SkΩ E → E := fun ω => ω.1 none
  let Y : ℕ → LQGMetric.SkΩ E → E := fun n ω => if ω ∈ N then Z ω else D.X' n ω
  have hZ : Measurable Z := (measurable_pi_apply _).comp measurable_fst
  have hY n : Measurable (Y n) := Measurable.ite hNm hZ (D.measurable_X' n)
  have lawY n : Pr.map (Y n) = μ n := by
    change Pr.map (Y n) = (mp n : Measure E)
    rw [← D.map_X' n]
    apply Measure.map_congr
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω
    simp [Y, hω]
  have lawZ : Pr.map Z = ν := by
    ext A hA
    rw [Measure.map_apply hZ hA]
    exact D.prob_coord none hA
  have hc ω : Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω)) := by
    by_cases hω : ω ∈ N
    · simpa only [Y, if_pos hω] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => Z ω) atTop (𝓝 (Z ω)))
    · have hgood : ω ∈ D.good ∩ D.badᶜ := by
        by_contra hn
        exact hω (hN hn)
      simpa only [Y, if_neg hω, Z] using D.tendsto_X' hgood.1 hgood.2
  have hma : Measurable (fun x => ENNReal.ofReal (1+(M x)^α)) :=
    (measurable_const.add (hM.pow_const α)).ennreal_ofReal
  have H := eventually_lintegral_le_of_larger_moment Pr
    (f := fun n ω => f (Y n ω)) (M := fun n ω => M (Y n ω)) (g := fun ω => g (Z ω))
    (fun n => hf.comp (hY n)) (fun n => hM.comp (hY n)) (hg.comp hZ)
    (fun n ω => h0 _) hθ hα hK (fun n ω => hbound _) (fun n => ?_)
    (.of_forall fun ω => hpath (fun n => Y n ω) (Z ω) (hc ω)) hε
  · filter_upwards [H] with n hn
    rw [← lintegral_map hf (hY n), ← lintegral_map hg hZ, lawY, lawZ] at hn
    exact hn
  · rw [← lintegral_map hma (hY n), lawY]
    exact hmoment n

open S08

def pairMaximum (x : VectorPath) (t : ℝ≥0) : ℝ :=
  coordinateMaximum x 0 t + coordinateMaximum x 1 t

lemma pairMaximum_nonneg (x : VectorPath) (t : ℝ≥0) : 0 ≤ pairMaximum x t :=
  add_nonneg (coordinateMaximum_nonneg x 0 t) (coordinateMaximum_nonneg x 1 t)

lemma measurable_pairMaximum (t : ℝ≥0) : Measurable (fun x => pairMaximum x t) :=
  (measurable_coordinateMaximum 0 t).add (measurable_coordinateMaximum 1 t)

def survivalWeight (b : Finset (Fin 2)) (σ : ℝ) (s t : ℝ≥0) (u θ e : ℝ)
    (x : VectorPath) : ℝ≥0∞ :=
  if vectorSurvives x b σ s u then ENNReal.ofReal (1+(pairMaximum x t+e)^θ) else 0

lemma measurable_survivalWeight (b : Finset (Fin 2)) (σ : ℝ) (s t : ℝ≥0) (u θ e : ℝ) :
    Measurable (survivalWeight b σ s t u θ e) :=
  Measurable.ite (measurableSet_vectorSurvives b σ s u)
    (measurable_const.add (((measurable_pairMaximum t).add_const e).pow_const θ)).ennreal_ofReal
    measurable_const

lemma eventually_survivalWeight {z : ℕ → VectorPath} {x : VectorPath}
    (hz : Tendsto z atTop (𝓝 x)) {s S t : ℝ≥0} (hs : s < S)
    {u θ : ℝ} (hu : 0 < u) (hθ : 0 ≤ θ) (b : Finset (Fin 2))
    {σ : ℝ} (hσ : |σ| = 1) :
    ∀ᶠ n in atTop, survivalWeight b σ S t u θ 0 (z n) ≤
      survivalWeight b σ s (t+1) (2*u) θ 2 x := by
  filter_upwards [eventually_path_comparison hz hs hu b hσ] with n hn
  unfold survivalWeight
  split_ifs with hsurv hlim
  · apply ENNReal.ofReal_le_ofReal
    apply add_le_add le_rfl
    apply Real.rpow_le_rpow (by simpa using pairMaximum_nonneg (z n) t) _ hθ
    dsimp [pairMaximum]
    linarith [hn.2 0, hn.2 1]
  · exact (hlim (hn.1 hsurv)).elim
  · exact zero_le
  · exact le_rfl

lemma weak_survivalWeight_upper {μ : ℕ → Measure VectorPath} {ν : Measure VectorPath}
    (hp : ∀ n, IsProbabilityMeasure (μ n)) [IsProbabilityMeasure ν]
    (hw : S03.WeakLimit μ ν) {s S t : ℝ≥0} (hs : s < S)
    {u θ α K : ℝ} (hu : 0 < u) (hθ : 0 ≤ θ) (hα : θ < α) (hK : 0 < K)
    (hmoment : ∀ n, ∫⁻ x, ENNReal.ofReal (1+(pairMaximum x t)^α) ∂μ n ≤ ENNReal.ofReal K)
    (b : Finset (Fin 2)) {σ : ℝ} (hσ : |σ| = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∫⁻ x, survivalWeight b σ S t u θ 0 x ∂μ n) ≤
      (∫⁻ x, survivalWeight b σ s (t+1) (2*u) θ 2 x ∂ν) + ENNReal.ofReal ε := by
  apply weak_lintegral_upper hp hw (measurable_survivalWeight ..)
    (measurable_survivalWeight ..) (measurable_pairMaximum t)
    (fun x => pairMaximum_nonneg x t) hθ hα hK ?_ hmoment ?_ hε
  · intro x
    simp only [survivalWeight, add_zero]
    split_ifs <;> simp
  · intro z x hz
    exact eventually_survivalWeight hz hs hu hθ b hσ

end CriticalFK.P421
