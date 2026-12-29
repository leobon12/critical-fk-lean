import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Lattice inversion by Fubini, for one and for two integer coordinates. -/
noncomputable section
open MeasureTheory Set
open scoped Topology ENNReal BigOperators
namespace CriticalFK.P33

/-- `exp(i x)`. -/
def ph (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

lemma ph_add (x y : ℝ) : ph (x + y) = ph x * ph y := by
  unfold ph; rw [← Complex.exp_add]; push_cast; ring_nf

@[simp] lemma ph_zero : ph 0 = 1 := by simp [ph]

@[simp] lemma norm_ph (x : ℝ) : ‖ph x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

lemma continuous_ph : Continuous ph := by unfold ph; fun_prop

def torus : Set ℝ := Icc (-Real.pi) Real.pi

lemma integral_ph_int (k : ℤ) :
    ∫ θ in torus, ph (θ * k) = if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  have hpi := Real.pi_pos
  rw [torus, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  split_ifs with h
  · subst h
    simp
    ring
  · have hk : (k : ℂ) * Complex.I ≠ 0 := by simp [h]
    have he : (fun θ : ℝ => ph (θ * k)) = fun θ : ℝ => Complex.exp ((k * Complex.I) * θ) := by
      funext θ; unfold ph; push_cast; ring_nf
    rw [he, integral_exp_mul_complex hk]
    have : Complex.exp (k * Complex.I * (Real.pi : ℝ)) =
        Complex.exp (k * Complex.I * ((-Real.pi : ℝ))) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨k, by push_cast; ring⟩
    rw [this, sub_self, zero_div]

lemma ofReal_measure_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {E : Set Ω} (hE : MeasurableSet E) :
    (((μ E).toReal : ℝ) : ℂ) = ∫ ω, E.indicator (fun _ => (1 : ℂ)) ω ∂μ := by
  rw [integral_indicator hE, setIntegral_const]
  simp [measureReal_def]

theorem inversion_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : Ω → ℤ} (hS : Measurable S) (k : ℤ) :
    (((μ {ω | S ω = k}).toReal : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in torus, (∫ ω, ph (θ * S ω) ∂μ) * ph (-(θ * k)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hSr : Measurable (fun ω => (S ω : ℝ)) := (measurable_of_countable _).comp hS
  have hint : Integrable (fun x : ℝ × Ω => ph (x.1 * S x.2) * ph (-(x.1 * k)))
      ((volume.restrict torus).prod μ) := by
    have : IsFiniteMeasure (volume.restrict torus) := by unfold torus; infer_instance
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun x => by simp)
    exact ((continuous_ph.measurable.comp (measurable_fst.mul (hSr.comp measurable_snd))).mul
      (continuous_ph.measurable.comp (measurable_fst.mul_const _).neg)).aestronglyMeasurable
  have h1 : ∫ θ in torus, (∫ ω, ph (θ * S ω) ∂μ) * ph (-(θ * k)) =
      ∫ ω, (∫ θ in torus, ph (θ * S ω) * ph (-(θ * k))) ∂μ := by
    simp_rw [← integral_mul_const]
    exact integral_integral_swap (f := fun θ ω => ph (θ * S ω) * ph (-(θ * k))) hint
  have h2 : ∀ ω, ∫ θ in torus, ph (θ * S ω) * ph (-(θ * k)) =
      (2 * Real.pi : ℂ) * ({ω | S ω = k} : Set Ω).indicator (fun _ => (1 : ℂ)) ω := by
    intro ω
    have : (fun θ : ℝ => ph (θ * S ω) * ph (-(θ * k))) = fun θ : ℝ => ph (θ * (S ω - k : ℤ)) := by
      funext θ; rw [← ph_add]; congr 1; push_cast; ring
    rw [this, integral_ph_int]
    by_cases h : S ω = k <;> simp [h, sub_eq_zero]
  rw [h1]
  simp_rw [h2]
  rw [integral_const_mul, ← ofReal_measure_eq μ (E := {ω | S ω = k}) (hS (measurableSet_singleton k)), ← mul_assoc,
    inv_mul_cancel₀ (by simp [hpi]), one_mul]

theorem inversion_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : Ω → ℤ × ℤ} (hS : Measurable S) (z : ℤ × ℤ) :
    (((μ {ω | S ω = z}).toReal : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ ^ 2 * ∫ θ in torus ×ˢ torus,
        (∫ ω, ph (θ.1 * (S ω).1 + θ.2 * (S ω).2) ∂μ) * ph (-(θ.1 * z.1 + θ.2 * z.2)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hS1 : Measurable (fun ω => ((S ω).1 : ℝ)) := (measurable_of_countable _).comp hS.fst
  have hS2 : Measurable (fun ω => ((S ω).2 : ℝ)) := (measurable_of_countable _).comp hS.snd
  have : IsFiniteMeasure (volume.restrict torus) := by unfold torus; infer_instance
  have hr : (volume : Measure (ℝ × ℝ)).restrict (torus ×ˢ torus) =
      (volume.restrict torus).prod (volume.restrict torus) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hint : Integrable (fun x : (ℝ × ℝ) × Ω =>
      ph (x.1.1 * (S x.2).1 + x.1.2 * (S x.2).2) * ph (-(x.1.1 * z.1 + x.1.2 * z.2)))
      ((volume.restrict (torus ×ˢ torus)).prod μ) := by
    rw [hr]
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun x => by simp)
    refine ((continuous_ph.measurable.comp ?_).mul
      (continuous_ph.measurable.comp ?_)).aestronglyMeasurable
    · exact (measurable_fst.fst.mul (hS1.comp measurable_snd)).add
        (measurable_fst.snd.mul (hS2.comp measurable_snd))
    · exact ((measurable_fst.fst.mul_const _).add (measurable_fst.snd.mul_const _)).neg
  have h1 : ∫ θ in torus ×ˢ torus, (∫ ω, ph (θ.1 * (S ω).1 + θ.2 * (S ω).2) ∂μ) *
        ph (-(θ.1 * z.1 + θ.2 * z.2)) =
      ∫ ω, (∫ θ in torus ×ˢ torus, ph (θ.1 * (S ω).1 + θ.2 * (S ω).2) *
        ph (-(θ.1 * z.1 + θ.2 * z.2))) ∂μ := by
    simp_rw [← integral_mul_const]
    exact integral_integral_swap (f := fun θ : ℝ × ℝ => fun ω =>
      ph (θ.1 * (S ω).1 + θ.2 * (S ω).2) * ph (-(θ.1 * z.1 + θ.2 * z.2))) hint
  have h2 : ∀ ω, ∫ θ in torus ×ˢ torus, ph (θ.1 * (S ω).1 + θ.2 * (S ω).2) *
        ph (-(θ.1 * z.1 + θ.2 * z.2)) =
      (2 * Real.pi : ℂ) ^ 2 * ({ω | S ω = z} : Set Ω).indicator (fun _ => (1 : ℂ)) ω := by
    intro ω
    have : (fun θ : ℝ × ℝ => ph (θ.1 * (S ω).1 + θ.2 * (S ω).2) *
        ph (-(θ.1 * z.1 + θ.2 * z.2))) =
        fun θ : ℝ × ℝ => ph (θ.1 * ((S ω).1 - z.1 : ℤ)) * ph (θ.2 * ((S ω).2 - z.2 : ℤ)) := by
      funext θ; rw [← ph_add, ← ph_add]; congr 1; push_cast; ring
    rw [this, hr, integral_prod_mul (fun x : ℝ => ph (x * ((S ω).1 - z.1 : ℤ)))
      (fun y : ℝ => ph (y * ((S ω).2 - z.2 : ℤ))), integral_ph_int, integral_ph_int]
    by_cases h : S ω = z
    · simp [h]; ring
    · rcases not_and_or.1 (fun hh : (S ω).1 = z.1 ∧ (S ω).2 = z.2 => h (Prod.ext hh.1 hh.2))
        with h' | h' <;> simp [h, h', sub_eq_zero]
  rw [h1]
  simp_rw [h2]
  rw [integral_const_mul, ← ofReal_measure_eq μ (E := {ω | S ω = z}) (hS (measurableSet_singleton z)), ← mul_assoc,
    ← mul_pow, inv_mul_cancel₀ (by simp [hpi]), one_pow, one_mul]

end CriticalFK.P33
