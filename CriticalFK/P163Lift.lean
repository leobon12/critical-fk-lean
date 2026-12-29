import CriticalFK.S03DefsUnits
import IGBlueprint.Lib.N8_4UpReduce

/-! The proved Skorokhod/disintegration theorem lifts converging observations
to exact laws on two possibly different standard Borel source spaces. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical BoundedContinuousFunction
namespace CriticalFK.P163

theorem couple_observations {X Y S : Type}
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : ℕ → Measure X) (ν : Measure Y)
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (f : ℕ → X → S) (g : Y → S) (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hw : S03.WeakLimit (fun n => (μ n).map (f n)) (ν.map g)) :
    ∃ Q : Measure ((ℕ → X) × Y), IsProbabilityMeasure Q ∧
      (∀ n, Q.map (fun q => q.1 n) = μ n) ∧ Q.map Prod.snd = ν ∧
      ∀ᵐ q ∂Q, Tendsto (fun n => f n (q.1 n)) atTop (𝓝 (g q.2)) := by
  let x₀ : X := Classical.arbitrary X
  let y₀ : Y := Classical.arbitrary Y
  let η := (Measure.dirac x₀).prod ν
  let ηn : ℕ → Measure (X × Y) := fun n => (μ n).prod (Measure.dirac y₀)
  have hη : η.map Prod.snd = ν := by simp [η]
  have hηn : ∀ n, (ηn n).map Prod.fst = μ n := fun n => by simp [ηn]
  have hc : ∀ H : S →ᵇ ℝ, Tendsto
      (fun n => ∫ c, H (f n c.1) ∂ηn n) atTop (𝓝 (∫ c, H (g c.2) ∂η)) := by
    intro H
    have hi : ∀ n, (∫ c, H (f n c.1) ∂ηn n) = ∫ x, H x ∂(μ n).map (f n) := by
      intro n
      rw [integral_map (hf n).aemeasurable H.continuous.aestronglyMeasurable, ← hηn n]
      exact (integral_map measurable_fst.aemeasurable
        (H.continuous.measurable.comp (hf n)).aestronglyMeasurable).symm
    have hj : (∫ c, H (g c.2) ∂η) = ∫ y, H y ∂ν.map g := by
      rw [integral_map hg.aemeasurable H.continuous.aestronglyMeasurable, ← hη]
      exact (integral_map measurable_snd.aemeasurable
        (H.continuous.measurable.comp hg).aestronglyMeasurable).symm
    simpa only [hi, hj] using hw.2.2 H
  obtain ⟨R, hR, hr, hrs, hlim⟩ := IGBlueprint.Lib.N8_4.couple η ηn
    (fun c => g c.2) (hg.comp measurable_snd) (fun n c => f n c.1)
    (fun n => (hf n).comp measurable_fst) hc
  let := hR
  let Φ : (X × Y) × (ℕ → X × Y) → (ℕ → X) × Y :=
    fun q => (fun n => (q.2 n).1, q.1.2)
  have hΦ : Measurable Φ :=
    (Measurable.of_eval fun n => measurable_fst.comp
      ((measurable_pi_apply n).comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst)
  refine ⟨R.map Φ, inferInstance, fun n => ?_, ?_, ?_⟩
  · have hn : Measurable (fun q : (ℕ → X) × Y => q.1 n) :=
      (measurable_pi_apply n).comp measurable_fst
    have hn' : Measurable (fun q : (X × Y) × (ℕ → X × Y) => q.2 n) :=
      (measurable_pi_apply n).comp measurable_snd
    rw [Measure.map_map hn hΦ]
    change R.map (Prod.fst ∘ (fun q => q.2 n)) = _
    rw [← Measure.map_map measurable_fst hn',
      hrs, hηn]
  · rw [Measure.map_map measurable_snd hΦ]
    change R.map (Prod.snd ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_snd measurable_fst, hr, hη]
  · apply (ae_map_iff hΦ.aemeasurable (measurableSet_tendsto_fun
      (fun n => (hf n).comp ((measurable_pi_apply n).comp measurable_fst))
      (hg.comp measurable_snd))).mpr
    exact hlim

#print axioms couple_observations
end CriticalFK.P163
