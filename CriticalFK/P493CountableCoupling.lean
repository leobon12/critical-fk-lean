import CriticalFK.P493MatchingMeasurable
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Countable kernels specified by densities, and their two marginals. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
variable {O X : Type*} [MeasurableSpace O] [MeasurableSpace X]

def countableDensityLaw (ρ : Measure O) (p : ℕ → O → ℝ≥0∞) : Measure (O × ℕ) :=
  Measure.sum fun n => (ρ.withDensity (p n)).map (fun o => (o, n))

theorem lintegral_countableDensityLaw (ρ : Measure O)
    {p : ℕ → O → ℝ≥0∞} (hp : ∀ n, Measurable (p n))
    {f : O × ℕ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂countableDensityLaw ρ p) =
      ∑' n, ∫⁻ o, p n o * f (o, n) ∂ρ := by
  rw [countableDensityLaw, lintegral_sum_measure]
  congr 1
  funext n
  have hn : Measurable (fun o : O => (o, n)) := measurable_id.prodMk measurable_const
  rw [lintegral_map hf hn]
  exact lintegral_withDensity_eq_lintegral_mul ρ (hp n) (hf.comp hn)

theorem lintegral_countableDensityLaw' (ρ : Measure O)
    {p : ℕ → O → ℝ≥0∞} (hp : ∀ n, Measurable (p n))
    {f : O × ℕ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂countableDensityLaw ρ p) =
      ∫⁻ o, ∑' n, p n o * f (o, n) ∂ρ := by
  rw [lintegral_countableDensityLaw ρ hp hf]
  symm
  apply lintegral_tsum
  intro n
  exact ((hp n).mul (hf.comp (measurable_id.prodMk
    (measurable_const : Measurable (fun _ : O => n))))).aemeasurable

theorem countableDensityLaw_fst (ρ : Measure O)
    {p : ℕ → O → ℝ≥0∞} (hp : ∀ n, Measurable (p n))
    (hs : ∀ o, ∑' n, p n o = 1) :
    (countableDensityLaw ρ p).map Prod.fst = ρ := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_fst]
  have hm : Measurable (fun z : O × ℕ => f z.1) := hf.comp measurable_fst
  rw [lintegral_countableDensityLaw' ρ hp hm]
  apply lintegral_congr
  intro o
  simp only [ENNReal.tsum_mul_right, hs, one_mul]

theorem countableDensityLaw_probability (ρ : Measure O) [IsProbabilityMeasure ρ]
    {p : ℕ → O → ℝ≥0∞} (hp : ∀ n, Measurable (p n))
    (hs : ∀ o, ∑' n, p n o = 1) :
    IsProbabilityMeasure (countableDensityLaw ρ p) := by
  constructor
  have h := congrArg (fun m : Measure O => m univ) (countableDensityLaw_fst ρ hp hs)
  simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h

def completedCoupling (ρ : Measure O) (μ : Measure X) (p : ℕ → O → ℝ≥0∞)
    (f : ℕ → O × X → ℝ≥0∞) : Measure ((O × X) × ℕ) :=
  countableDensityLaw (ρ.prod μ) fun n z =>
    completedFlow μ (fun i => p i z.1) (fun i x => f i (z.1, x)) n z.2

theorem completedCoupling_row (ρ : Measure O) (μ : Measure X) [IsProbabilityMeasure μ]
    {p : ℕ → O → ℝ≥0∞} (hp : ∀ n, Measurable (p n))
    (hs : ∀ o, ∑' n, p n o = 1)
    {f : ℕ → O × X → ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (hrow : ∀ o x, ∑' n, f n (o, x) ≤ 1)
    (hcol : ∀ o n, (∫⁻ x, f n (o, x) ∂μ) ≤ p n o) :
    (completedCoupling ρ μ p f).map Prod.fst = ρ.prod μ := by
  apply countableDensityLaw_fst _ (measurable_completedFlow_parameter μ hp hf)
  intro z
  exact completedFlow_tsum μ (hs z.1)
    (fun n => (hf n).comp measurable_prodMk_left) (hrow z.1) (hcol z.1) z.2

theorem completedCoupling_column (ρ : Measure O) [SFinite ρ]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {p : ℕ → O → ℝ≥0∞} (hp : ∀ n, Measurable (p n))
    {f : ℕ → O × X → ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (hrow : ∀ o x, ∑' n, f n (o, x) ≤ 1)
    (hcol : ∀ o n, (∫⁻ x, f n (o, x) ∂μ) ≤ p n o) :
    (completedCoupling ρ μ p f).map (fun z => (z.1.1, z.2)) =
      countableDensityLaw ρ p := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hπ : Measurable (fun z : (O × X) × ℕ => (z.1.1, z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hgm : Measurable (fun z : (O × X) × ℕ => g (z.1.1, z.2)) := hg.comp hπ
  rw [lintegral_map hg hπ, completedCoupling,
    lintegral_countableDensityLaw _ (measurable_completedFlow_parameter μ hp hf)
      hgm, lintegral_countableDensityLaw ρ hp hg]
  congr 1
  funext n
  have hmg : Measurable (fun z : O × X =>
      completedFlow μ (fun i => p i z.1) (fun i x => f i (z.1, x)) n z.2 *
        g (z.1, n)) := (measurable_completedFlow_parameter μ hp hf n).mul
    (hg.comp (measurable_fst.prodMk measurable_const))
  rw [lintegral_prod _ hmg.aemeasurable]
  apply lintegral_congr
  intro o
  have hfo (i : ℕ) : Measurable (fun x : X => f i (o, x)) :=
    (hf i).comp measurable_prodMk_left
  change (∫⁻ x, completedFlow μ (fun i => p i o) (fun i x => f i (o, x)) n x *
    g (o, n) ∂μ) = p n o * g (o, n)
  rw [lintegral_mul_const (g (o, n)) (measurable_completedFlow μ (fun i => p i o) hfo n),
    completedFlow_integral μ hfo
      (hrow o) (hcol o) n]

theorem completedCoupling_probability (ρ : Measure O) [IsProbabilityMeasure ρ]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {p : ℕ → O → ℝ≥0∞} (hp : ∀ n, Measurable (p n))
    (hs : ∀ o, ∑' n, p n o = 1)
    {f : ℕ → O × X → ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (hrow : ∀ o x, ∑' n, f n (o, x) ≤ 1)
    (hcol : ∀ o n, (∫⁻ x, f n (o, x) ∂μ) ≤ p n o) :
    IsProbabilityMeasure (completedCoupling ρ μ p f) := by
  constructor
  have h := congrArg (fun m : Measure (O × X) => m univ)
    (completedCoupling_row ρ μ hp hs hf hrow hcol)
  simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h

#print axioms completedCoupling_row
#print axioms completedCoupling_column
end CriticalFK.P493
