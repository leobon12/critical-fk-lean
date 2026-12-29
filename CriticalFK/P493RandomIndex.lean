import CriticalFK.P493AreaKernel
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! An independent sampler remains accurate at a random diverging perimeter. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P493

variable {X Z E : Type} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace E]

theorem measurable_nat_choice (p : X → ℕ) (f : ℕ → Z → E)
    (hp : Measurable p) (hf : ∀ n, Measurable (f n)) :
    Measurable fun z : X × Z => f (p z.1) z.2 := by
  have hm : Measurable (Function.uncurry f) :=
    measurable_from_prod_countable_right hf
  exact hm.comp ((hp.comp measurable_fst).prodMk measurable_snd)

theorem random_index_events (μ : Measure X) (ν : Measure Z)
    [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (p : ℕ → X → ℕ) (hp : ∀ n, Measurable (p n))
    (htop : ∀ᵐ x ∂μ, Tendsto (fun n => p n x) atTop atTop)
    (B : ℕ → Set Z) (hB : ∀ n, MeasurableSet (B n))
    (hlim : Tendsto (fun n => ν (B n)) atTop (𝓝 0)) :
    Tendsto (fun n => (μ.prod ν) {z | z.2 ∈ B (p n z.1)}) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : MeasurableSet {z : X × Z | z.2 ∈ B (p n z.1)} := by
    have he : {z : X × Z | z.2 ∈ B (p n z.1)} =
        ⋃ j : ℕ, {x | p n x = j} ×ˢ B j := by ext z; simp
    rw [he]
    exact MeasurableSet.iUnion fun j => ((hp n) (measurableSet_singleton j)).prod (hB j)
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun n x => ν (B (p n x))) (f := fun _ => 0) (fun _ => 1)
    (fun n => (measurable_of_countable (fun j : ℕ => ν (B j))).comp (hp n))
    (fun n => Eventually.of_forall fun x => prob_le_one)
    (by simp [measure_ne_top]) (htop.mono fun x hx => hlim.comp hx)
  simp only [lintegral_zero] at h
  convert h using 1
  funext n
  exact Measure.prod_apply (hmeas n)

theorem random_index_inMeasure (μ : Measure X) (ν : Measure Z)
    [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (p : ℕ → X → ℕ) (hp : ∀ n, Measurable (p n))
    (htop : ∀ᵐ x ∂μ, Tendsto (fun n => p n x) atTop atTop)
    (f : ℕ → Z → ℝ) (g : Z → ℝ) (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hlim : TendstoInMeasure ν f atTop g) :
    TendstoInMeasure (μ.prod ν) (fun n z => f (p n z.1) z.2) atTop (fun z => g z.2) := by
  rw [tendstoInMeasure_iff_dist] at hlim ⊢
  intro ε hε
  exact random_index_events μ ν p hp htop
    (fun j => {z | ε ≤ dist (f j z) (g z)})
    (fun j => measurableSet_le measurable_const ((hf j).dist hg)) (hlim ε hε)

#print axioms random_index_inMeasure
end CriticalFK.P493
