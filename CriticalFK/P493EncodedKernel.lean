import CriticalFK.P493NullCover
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Encoding a countable conditional law by natural numbers. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
variable {O Y : Type*} [MeasurableSpace O] [MeasurableSpace Y]
  [Countable Y] [MeasurableSingletonClass Y]

def countableKernelLaw (ρ : Measure O) (κ : O → Measure Y) : Measure (O × Y) :=
  Measure.sum fun y => (ρ.withDensity fun o => κ o {y}).map (fun o => (o, y))

theorem lintegral_countableKernelLaw (ρ : Measure O)
    {κ : O → Measure Y} (hκ : Measurable κ)
    {g : O × Y → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g z ∂countableKernelLaw ρ κ) = ∫⁻ o, ∫⁻ y, g (o, y) ∂κ o ∂ρ := by
  rw [countableKernelLaw, lintegral_sum_measure]
  have he (y : Y) : (∫⁻ z, g z ∂(ρ.withDensity fun o => κ o {y}).map (fun o => (o, y))) =
      ∫⁻ o, κ o {y} * g (o, y) ∂ρ := by
    have hm : Measurable (fun o : O => (o, y)) := measurable_id.prodMk measurable_const
    rw [lintegral_map hg hm]
    exact lintegral_withDensity_eq_lintegral_mul ρ
      ((Measure.measurable_coe (measurableSet_singleton y)).comp hκ) (hg.comp hm)
  simp_rw [he]
  have hm (y : Y) : Measurable (fun o : O => κ o {y} * g (o, y)) :=
    ((Measure.measurable_coe (measurableSet_singleton y)).comp hκ).mul
      (hg.comp (measurable_id.prodMk measurable_const))
  rw [← lintegral_tsum (fun y => (hm y).aemeasurable)]
  apply lintegral_congr
  intro o
  rw [lintegral_countable']
  exact tsum_congr fun y => mul_comm _ _

def encodedWeights (κ : O → Measure Y) (e : Y → ℕ) (n : ℕ) (o : O) : ℝ≥0∞ :=
  (κ o).map e {n}

theorem measurable_encodedWeights {κ : O → Measure Y} (hκ : Measurable κ)
    (e : Y → ℕ) (n : ℕ) : Measurable (encodedWeights κ e n) :=
  (Measure.measurable_coe (measurableSet_singleton n)).comp
    ((Measure.measurable_map e (measurable_of_countable e)).comp hκ)

theorem encodedWeights_sum {κ : O → Measure Y} (hκ : ∀ o, IsProbabilityMeasure (κ o))
    (e : Y → ℕ) (o : O) : ∑' n, encodedWeights κ e n o = 1 := by
  haveI := hκ o
  haveI : IsProbabilityMeasure ((κ o).map e) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_of_countable e).aemeasurable).2 inferInstance
  have h := lintegral_countable' (μ := (κ o).map e) (fun _ : ℕ => (1 : ℝ≥0∞))
  simpa [encodedWeights] using h.symm

theorem countableKernelLaw_encode (ρ : Measure O)
    {κ : O → Measure Y} (hκ : Measurable κ) (e : Y → ℕ) :
    (countableKernelLaw ρ κ).map (fun z => (z.1, e z.2)) =
      countableDensityLaw ρ (encodedWeights κ e) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hE : Measurable (fun z : O × Y => (z.1, e z.2)) :=
    measurable_fst.prodMk ((measurable_of_countable e).comp measurable_snd)
  have hge : Measurable (fun z : O × Y => g (z.1, e z.2)) := hg.comp hE
  rw [lintegral_map hg hE, lintegral_countableKernelLaw ρ hκ hge,
    lintegral_countableDensityLaw' ρ (measurable_encodedWeights hκ e) hg]
  apply lintegral_congr
  intro o
  have hgo : Measurable (fun n : ℕ => g (o, n)) := measurable_of_countable _
  have he := lintegral_map (μ := κ o) hgo (measurable_of_countable e)
  rw [← he, lintegral_countable']
  exact tsum_congr fun n => mul_comm _ _

theorem countableKernelLaw_decode (ρ : Measure O)
    {κ : O → Measure Y} (hκ : Measurable κ) (e : Y → ℕ) (d : ℕ → Y)
    (hde : ∀ y, d (e y) = y) :
    (countableDensityLaw ρ (encodedWeights κ e)).map (fun z => (z.1, d z.2)) =
      countableKernelLaw ρ κ := by
  have hD : Measurable (fun z : O × ℕ => (z.1, d z.2)) :=
    measurable_fst.prodMk ((measurable_of_countable d).comp measurable_snd)
  have hE : Measurable (fun z : O × Y => (z.1, e z.2)) :=
    measurable_fst.prodMk ((measurable_of_countable e).comp measurable_snd)
  rw [← countableKernelLaw_encode ρ hκ e, Measure.map_map hD hE]
  have he : (fun z : O × Y => (z.1, d (e z.2))) = id := by
    funext z
    simp only [hde, Prod.mk.eta, id_eq]
  simpa only [Function.comp_def, he, Measure.map_id]

#print axioms countableKernelLaw_encode
end CriticalFK.P493
