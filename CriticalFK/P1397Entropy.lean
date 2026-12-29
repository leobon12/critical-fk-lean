import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Prod

/-! P1397: entropy of a level average, from ONE density bound for the whole word.
Instead of superadditivity of the entropy: `log G ≤ A + exp (-A) G` for the product `G` of
the level densities, whose integral under the product reference is at most `3 ^ levels`. -/
noncomputable section
open MeasureTheory Set Filter InformationTheory
open scoped ENNReal BigOperators
namespace CriticalFK.P1397

section KL
variable {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

theorem rnDeriv_atoms (Q P : Measure X) [IsFiniteMeasure Q] [IsFiniteMeasure P] (h : Q ≪ P) :
    Q.rnDeriv P =ᵐ[P] fun x => Q {x} / P {x} := by
  have e : P.withDensity (fun x => Q {x} / P {x}) = Q := by
    refine Measure.ext_of_singleton fun x => ?_
    rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    by_cases h0 : P {x} = 0
    · rw [h0, h h0, zero_mul]
    · exact ENNReal.mul_div_cancel h0 (measure_ne_top _ _)
  have h2 := Measure.rnDeriv_withDensity P
    (measurable_of_countable (fun x => Q {x} / P {x}))
  rwa [e] at h2

theorem klDiv_le (Q P : Measure X) [IsFiniteMeasure Q] [IsFiniteMeasure P] (h : Q ≪ P) :
    klDiv Q P ≤ P univ +
      ∫⁻ x, ENNReal.ofReal (Real.log (1 + (Q {x} / P {x}).toReal)) ∂Q := by
  have hr := rnDeriv_atoms Q P h
  have e : ∫⁻ x, ENNReal.ofReal (Real.log (1 + (Q {x} / P {x}).toReal)) ∂Q =
      ∫⁻ x, Q.rnDeriv P x * ENNReal.ofReal (Real.log (1 + (Q {x} / P {x}).toReal)) ∂P :=
    (lintegral_rnDeriv_mul h (measurable_of_countable _).aemeasurable).symm
  rw [klDiv_eq_lintegral_klFun_of_ac h, e, ← lintegral_one,
    ← lintegral_add_left measurable_const]
  refine lintegral_mono_ae ?_
  filter_upwards [hr, Measure.rnDeriv_lt_top Q P] with x hx ht
  rw [← hx]
  set y := (Q.rnDeriv P x).toReal with hy
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  have e2 : Q.rnDeriv P x = ENNReal.ofReal y := (ENNReal.ofReal_toReal ht.ne).symm
  rw [e2, ← ENNReal.ofReal_mul hy0, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (mul_nonneg hy0 (Real.log_nonneg (by linarith)))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : y * Real.log y ≤ y * Real.log (1 + y) := by
    rcases hy0.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (by linarith)) hy0
  rw [klFun_apply]; linarith

end KL

/-- `log G ≤ A + exp (-A) G`, for a product of densities. -/
theorem sum_log_le {ι : Type*} (S : Finset ι) (φ : ι → ℝ≥0∞) (h1 : ∀ i ∈ S, 1 ≤ φ i) (A : ℝ)
    (hA : 0 ≤ A) :
    ∑ i ∈ S, ENNReal.ofReal (Real.log (φ i).toReal) ≤
      ENNReal.ofReal A + ENNReal.ofReal (Real.exp (-A)) * ∏ i ∈ S, φ i := by
  classical
  by_cases ht : ∃ i ∈ S, φ i = ∞
  · obtain ⟨i, hi, hφ⟩ := ht
    have hp : ∏ i ∈ S, φ i = ∞ := by
      rw [← Finset.mul_prod_erase S φ hi, hφ]
      refine ENNReal.top_mul ?_
      refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
      exact (zero_lt_one.trans_le (h1 j (Finset.mem_of_mem_erase hj))).ne'
    rw [hp, ENNReal.mul_top (by simpa using Real.exp_pos _), add_top]
    exact le_top
  · push Not at ht
    have h2 : ∀ i ∈ S, 1 ≤ (φ i).toReal := fun i hi => by
      simpa using ENNReal.toReal_mono (ht i hi) (h1 i hi)
    have hpos : 0 < ∏ i ∈ S, (φ i).toReal := Finset.prod_pos fun i hi => by linarith [h2 i hi]
    have e1 : ∏ i ∈ S, φ i = ENNReal.ofReal (∏ i ∈ S, (φ i).toReal) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ => ENNReal.toReal_nonneg]
      exact Finset.prod_congr rfl fun i hi => (ENNReal.ofReal_toReal (ht i hi)).symm
    rw [← ENNReal.ofReal_sum_of_nonneg fun i hi => Real.log_nonneg (h2 i hi),
      ← Real.log_prod fun i hi => by linarith [h2 i hi], e1,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add hA (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set G := ∏ i ∈ S, (φ i).toReal
    have h3 := Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos (-A)) hpos)
    rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at h3
    linarith

section Levels
variable {Y : Type*} [MeasurableSpace Y]

/-- Uniform mixture over the levels. -/
def avg (L : Finset ℤ) (μ : ℤ → Measure Y) : Measure (ℤ × Y) :=
  (L.card : ℝ≥0∞)⁻¹ • ∑ i ∈ L, (μ i).map (Prod.mk i)

variable [MeasurableSpace (Option (ℤ × Y))]

def padded (μ : Measure (ℤ × Y)) : Measure (Option (ℤ × Y)) :=
  μ.map some + (1 - μ univ) • Measure.dirac none

end Levels

section Main
variable {Ω W Y : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Y]
  [Countable Ω] [MeasurableSingletonClass Ω] [Countable W] [MeasurableSingletonClass W]
  [Countable Y] [MeasurableSingletonClass Y]

/-- The part of the law at level `i` which is not masked. -/
def masked (ν : Measure Ω) (M : ℤ → Set Ω) (Z : ℤ → Ω → Y) (i : ℤ) : Measure Y :=
  (ν.restrict (M i)).map (Z i)

variable {ν : Measure Ω} [IsProbabilityMeasure ν] {ρ : Measure W} {Φ : Ω → W} {K : ℝ}
  {M : ℤ → Set Ω} {Z : ℤ → Ω → Y} {R : ℤ → W → Y} {μ : ℤ → Measure Y}

omit [IsProbabilityMeasure ν] in
theorem masked_lintegral_le (g : Y → ℝ≥0∞) (i : ℤ)
    (hZ : ∀ᵐ ω ∂ν, ω ∈ M i → Z i ω = R i (Φ ω)) :
    ∫⁻ y, g y ∂masked ν M Z i ≤ ∫⁻ w, g (R i w) ∂ν.map Φ := by
  rw [masked, lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_map' (Measurable.aemeasurable (by
      exact (measurable_of_countable g).comp (by
        have : Measurable fun w => R i w := measurable_of_countable _
        exact this))) (measurable_of_countable _).aemeasurable,
    ← lintegral_indicator (Set.to_countable _).measurableSet]
  refine lintegral_mono_ae ?_
  filter_upwards [hZ] with ω h
  by_cases hω : ω ∈ M i
  · rw [indicator_of_mem hω, h hω]
  · rw [indicator_of_notMem hω]; exact zero_le

/-- The density of the level law, with the reference halved, plus one. -/
def dens (ν : Measure Ω) (M : ℤ → Set Ω) (Z : ℤ → Ω → Y) (μ : ℤ → Measure Y) (i : ℤ) (y : Y) :
    ℝ≥0∞ := 1 + 2 * (masked ν M Z i {y} / μ i {y})

theorem dens_lintegral (i : ℤ) [IsProbabilityMeasure (μ i)] :
    ∫⁻ y, dens ν M Z μ i y ∂μ i ≤ 3 := by
  have h1 : masked ν M Z i univ ≤ 1 := by
    rw [masked, Measure.map_apply (measurable_of_countable _) .univ, preimage_univ,
      Measure.restrict_apply_univ]
    exact prob_le_one
  have h2 : ∫⁻ y, masked ν M Z i {y} / μ i {y} ∂μ i ≤ 1 := by
    refine le_trans ?_ h1
    rw [lintegral_countable', ← Measure.tsum_indicator_apply_singleton _ univ .univ]
    refine ENNReal.tsum_le_tsum fun y => ?_
    rw [indicator_of_mem (mem_univ y)]
    exact ENNReal.mul_le_of_le_div le_rfl
  unfold dens
  rw [lintegral_add_left measurable_const, lintegral_const_mul _ (measurable_of_countable _),
    lintegral_one, measure_univ]
  calc (1 : ℝ≥0∞) + 2 * _ ≤ 1 + 2 * 1 := by gcongr
    _ = 3 := by norm_num

/-- The cost of one residue class of levels is paid once. -/
theorem class_le (hK : 0 ≤ K) (hν : ν.map Φ ≤ ENNReal.ofReal (Real.exp K) • ρ) (S : Finset ℤ)
    (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (hZ : ∀ i ∈ S, ∀ᵐ ω ∂ν, ω ∈ M i → Z i ω = R i (Φ ω))
    (hprod : ∀ φ : ℤ → Y → ℝ≥0∞, ∫⁻ w, ∏ i ∈ S, φ i (R i w) ∂ρ ≤ ∏ i ∈ S, ∫⁻ y, φ i y ∂μ i) :
    ∑ i ∈ S, ∫⁻ y, ENNReal.ofReal (Real.log (dens ν M Z μ i y).toReal) ∂masked ν M Z i ≤
      ENNReal.ofReal K + 2 * S.card + 1 := by
  have hm : ∀ {β : Type _} [MeasurableSpace β] (f : W → β), Measurable f :=
    fun f => measurable_of_countable f
  have h1 : (ν.map Φ) univ ≤ 1 := by
    rw [Measure.map_apply (measurable_of_countable _) .univ, preimage_univ]; exact prob_le_one
  set A : ℝ := K + 2 * S.card
  have hA : 0 ≤ A := by positivity
  calc _ ≤ ∑ i ∈ S, ∫⁻ w, ENNReal.ofReal (Real.log (dens ν M Z μ i (R i w)).toReal) ∂ν.map Φ :=
        Finset.sum_le_sum fun i hi => masked_lintegral_le _ i (hZ i hi)
    _ = ∫⁻ w, ∑ i ∈ S, ENNReal.ofReal (Real.log (dens ν M Z μ i (R i w)).toReal) ∂ν.map Φ :=
        (lintegral_finsetSum _ fun i _ => hm _).symm
    _ ≤ ∫⁻ w, (ENNReal.ofReal A + ENNReal.ofReal (Real.exp (-A)) *
          ∏ i ∈ S, dens ν M Z μ i (R i w)) ∂ν.map Φ :=
        lintegral_mono fun w => sum_log_le S _ (fun i _ => le_self_add) A hA
    _ = ENNReal.ofReal A * (ν.map Φ) univ + ENNReal.ofReal (Real.exp (-A)) *
          ∫⁻ w, ∏ i ∈ S, dens ν M Z μ i (R i w) ∂ν.map Φ := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ (hm _)]
    _ ≤ ENNReal.ofReal A * 1 + ENNReal.ofReal (Real.exp (-A)) *
          (ENNReal.ofReal (Real.exp K) * 3 ^ S.card) := by
        gcongr
        refine (lintegral_mono' hν le_rfl).trans ?_
        rw [lintegral_smul_measure, smul_eq_mul]
        gcongr
        refine (hprod _).trans ((Finset.prod_le_prod fun i _ => ?_).trans_eq
          (Finset.prod_const 3))
        have := hμ i
        exact dens_lintegral i
    _ ≤ (ENNReal.ofReal K + 2 * S.card) + 1 := by
        rw [mul_one]
        refine add_le_add (le_of_eq ?_) ?_
        · rw [ENNReal.ofReal_add hK (by positivity), ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        · have h3 : (3 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 2) := by
            have : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
            simpa using ENNReal.ofReal_le_ofReal this
          calc _ ≤ ENNReal.ofReal (Real.exp (-A)) *
                (ENNReal.ofReal (Real.exp K) * ENNReal.ofReal (Real.exp 2) ^ S.card) := by gcongr
            _ = 1 := by
              rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
                ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
                ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
              simp only [A]
              rw [show -(K + 2 * (S.card : ℝ)) + (K + S.card * 2) = 0 by ring]
              simp
    _ = _ := rfl

end Main

end CriticalFK.P1397
