import CriticalFK.P1298Map
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

/-! Weak limits of finite measures tested against functions with a moving parameter. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal BoundedContinuousFunction
namespace CriticalFK.P1298

theorem moving_limit {X N : Type} [TopologicalSpace X] [PseudoMetrizableSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace N] [PseudoMetrizableSpace N] [SecondCountableTopology N]
    [MeasurableSpace N] [BorelSpace N] (μ : ℕ → Measure N) (ν : Measure N)
    (h : S03.WeakLimit μ ν) (h0 : ν univ ≠ 0) (x : ℕ → X) (x₀ : X)
    (hx : Tendsto x atTop (𝓝 x₀)) (G : X × N →ᵇ ℝ) :
    Tendsto (fun j => ∫ n, G (x j, n) ∂μ j) atTop (𝓝 (∫ n, G (x₀, n) ∂ν)) := by
  have := h.1
  have := h.2.1
  have : Nonempty N := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact h0 (by rw [univ_eq_empty_iff.2 hn, measure_empty])
  let F : ℕ → FiniteMeasure N := fun j => ⟨μ j, h.1 j⟩
  let F0 : FiniteMeasure N := ⟨ν, h.2.1⟩
  have hF : Tendsto F atTop (𝓝 F0) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 h.2.2
  have hne : F0 ≠ 0 := by
    intro hz
    have : (F0 : Measure N) = 0 := by rw [hz]; rfl
    exact h0 (by change (F0 : Measure N) univ = 0; rw [this]; rfl)
  obtain ⟨hn, hm⟩ := (FiniteMeasure.tendsto_normalize_iff_tendsto hne).2 hF
  have hd : Tendsto (fun j => diracProba (x j)) atTop (𝓝 (diracProba x₀)) :=
    (continuous_diracProba.tendsto x₀).comp hx
  have hp := (ProbabilityMeasure.continuous_prod.tendsto (diracProba x₀, F0.normalize)).comp
    (hd.prodMk_nhds hn)
  have hi := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hp G
  have e : ∀ (H : FiniteMeasure N) (z : X), ∫ n, G (z, n) ∂(H : Measure N) =
      (H.mass : ℝ) * ∫ u, G u ∂((diracProba z).prod H.normalize : ProbabilityMeasure (X × N)) := by
    intro H z
    rw [ProbabilityMeasure.toMeasure_prod]
    change _ = (H.mass : ℝ) * ∫ u, G u ∂((Measure.dirac z).prod (H.normalize : Measure N))
    rw [Measure.dirac_prod, integral_map (measurable_prodMk_left).aemeasurable
      G.continuous.measurable.aestronglyMeasurable]
    conv_lhs => rw [H.self_eq_mass_smul_normalize]
    rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
    rfl
  have hmr : Tendsto (fun j => ((F j).mass : ℝ)) atTop (𝓝 (F0.mass : ℝ)) :=
    NNReal.tendsto_coe.2 hm
  have := hmr.mul hi
  refine (this.congr fun j => (e (F j) (x j)).symm).trans_eq ?_ 
  exact congrArg 𝓝 (e F0 x₀).symm

end CriticalFK.P1298
