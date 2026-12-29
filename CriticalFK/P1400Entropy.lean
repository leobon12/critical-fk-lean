import CriticalFK.P395Kernel

/-! P1400: the cost of an extension of a law on a countable space, bounded by exponential
moments of its conditional density. No integrability is needed: `1 + density` is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal BigOperators Classical
namespace CriticalFK.P1400

/-- Forget the second coordinate; the rest is the cost against the reference kernel. -/
theorem klDiv_split {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] [StandardBorelSpace W]
    [Nonempty W] (Q : Measure (Z × W)) [IsProbabilityMeasure Q] (ν : Measure Z)
    [IsProbabilityMeasure ν] (η : Kernel Z W) [IsMarkovKernel η] :
    klDiv Q (ν ⊗ₘ η) = klDiv Q.fst ν + klDiv Q (Q.fst ⊗ₘ η) := by
  have h : Q = Q.fst ⊗ₘ Q.condKernel := (Q.disintegrate Q.condKernel).symm
  calc klDiv Q (ν ⊗ₘ η) = klDiv (Q.fst ⊗ₘ Q.condKernel) (ν ⊗ₘ η) := by rw [← h]
    _ = klDiv Q.fst ν + klDiv (Q.fst ⊗ₘ Q.condKernel) (Q.fst ⊗ₘ η) := klDiv_compProd_eq_add _ _ _ _
    _ = _ := by rw [← h]

/-- `log (1 + y)`, as a nonnegative extended number. The value at infinity is not used. -/
def lg (y : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal (Real.log (1 + y.toReal))

lemma klFun_le {x : ℝ} (hx : 0 ≤ x) : klFun x ≤ x * Real.log (1+x) + 1 := by
  unfold klFun
  have h : x * Real.log x ≤ x * Real.log (1+x) := by
    rcases hx.eq_or_lt with rfl | h0
    · simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (by linarith)) hx
  linarith

section Countable
variable {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]

theorem klDiv_le_lg (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ᵐ x ∂μ, μ {x} / ν {x} < ∞) :
    klDiv μ ν ≤ (∫⁻ x, lg (μ {x} / ν {x}) ∂μ) + 1 := by
  set D : X → ℝ≥0∞ := fun x => μ {x} / ν {x} with hD
  have hDm : Measurable D := measurable_of_countable _
  have hpt : ∀ x, μ {x} = D x * ν {x} := by
    intro x
    by_cases h0 : ν {x} = 0
    · have : μ {x} = 0 := by
        by_contra hx
        have h1 := (ae_iff_of_countable.1 h) x hx
        rw [h0, ENNReal.div_zero hx] at h1
        exact lt_irrefl _ h1
      simp [this, h0]
    · exact (ENNReal.div_mul_cancel h0 (measure_ne_top _ _)).symm
  have hw : μ = ν.withDensity D := by
    refine Measure.ext_of_singleton fun x => ?_
    rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton, hpt]
  have hac : μ ≪ ν := by rw [hw]; exact withDensity_absolutelyContinuous _ _
  have hr : μ.rnDeriv ν =ᵐ[ν] D := by
    have := Measure.rnDeriv_withDensity ν hDm
    rwa [← hw] at this
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc _ ≤ ∫⁻ x, (D x * lg (D x) + 1) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hr, μ.rnDeriv_lt_top ν] with x hx hx'
        rw [hx] at hx' ⊢
        refine (ENNReal.ofReal_le_ofReal (klFun_le ENNReal.toReal_nonneg)).trans ?_
        refine ENNReal.ofReal_add_le.trans ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx'.ne,
          ENNReal.ofReal_one]
        exact le_rfl
    _ = (∫⁻ x, D x * lg (D x) ∂ν) + 1 := by
        rw [lintegral_add_right _ measurable_const]; simp
    _ = _ := by
        congr 1
        have h1 : ∫⁻ x, lg (D x) ∂μ = ∫⁻ x, lg (D x) ∂(ν.withDensity D) := by rw [← hw]
        change _ = ∫⁻ x, lg (D x) ∂μ
        rw [h1, lintegral_withDensity_eq_lintegral_mul _ hDm (measurable_of_countable _)]
        rfl

end Countable

/-- If the product of the factors `1 + y i` has a bounded mean, then so has the sum of the logarithms. -/
theorem sum_lg {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Finset I) (y : I → Ω → ℝ≥0∞) (hy : ∀ i, Measurable (y i)) {A : ℝ} (hA : 0 ≤ A)
    (h : ∫⁻ x, ∏ i ∈ S, (1 + y i x) ∂μ ≤ ENNReal.ofReal (Real.exp A)) :
    (∀ i ∈ S, ∀ᵐ x ∂μ, y i x < ∞) ∧
      ∑ i ∈ S, ∫⁻ x, lg (y i x) ∂μ ≤ ENNReal.ofReal (A + 1) := by
  have hm : Measurable fun x => ∏ i ∈ S, (1 + y i x) :=
    Finset.measurable_prod _ fun i _ => measurable_const.add (hy i)
  have hfin := ae_lt_top hm (h.trans_lt ENNReal.ofReal_lt_top).ne
  have hle : ∀ i ∈ S, ∀ x, y i x ≤ ∏ i ∈ S, (1 + y i x) := fun i hi x =>
    le_add_self.trans (Finset.single_le_prod (f := fun i => 1 + y i x)
      (fun _ _ => le_self_add) hi)
  refine ⟨fun i hi => hfin.mono fun x hx => (hle i hi x).trans_lt hx, ?_⟩
  have hlm : ∀ i, Measurable fun x => lg (y i x) := fun i => by
    unfold lg
    exact (Real.measurable_log.comp (measurable_const.add (hy i).ennreal_toReal)).ennreal_ofReal
  rw [← lintegral_finsetSum _ fun i _ => hlm i]
  have hpt : ∀ᵐ x ∂μ, ∑ i ∈ S, lg (y i x) ≤
      ENNReal.ofReal (Real.exp (-A)) * (∏ i ∈ S, (1 + y i x)) + ENNReal.ofReal A := by
    filter_upwards [hfin] with x hx
    have h1 : ∀ i ∈ S, (0:ℝ) < 1 + (y i x).toReal := fun i _ =>
      add_pos_of_pos_of_nonneg one_pos ENNReal.toReal_nonneg
    have h2 : (∏ i ∈ S, (1 + y i x)).toReal = ∏ i ∈ S, (1 + (y i x).toReal) := by
      rw [ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [ENNReal.toReal_add (by simp) ((hle i hi x).trans_lt hx).ne, ENNReal.toReal_one]
    set Y := ∏ i ∈ S, (1 + (y i x).toReal) with hY
    have hY0 : 0 < Y := Finset.prod_pos h1
    have h3 : ∑ i ∈ S, lg (y i x) = ENNReal.ofReal (Real.log Y) := by
      unfold lg
      rw [hY, Real.log_prod fun i hi => (h1 i hi).ne',
        ENNReal.ofReal_sum_of_nonneg fun i _ => Real.log_nonneg (by
          linarith [ENNReal.toReal_nonneg (a := y i x)])]
    have h4 : Real.log Y ≤ Real.exp (-A) * Y + A := by
      have h5 := Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos (-A)) hY0)
      rw [Real.log_mul (Real.exp_pos _).ne' hY0.ne', Real.log_exp] at h5
      linarith
    rw [h3]
    refine (ENNReal.ofReal_le_ofReal h4).trans (ENNReal.ofReal_add_le.trans ?_)
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← h2, ENNReal.ofReal_toReal hx.ne]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hm, lintegral_const,
    measure_univ, mul_one]
  calc _ ≤ ENNReal.ofReal (Real.exp (-A)) * ENNReal.ofReal (Real.exp A) + ENNReal.ofReal A := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          ← ENNReal.ofReal_add zero_le_one hA, add_comm]

/-- The conditional density of the second coordinate has mean at most one under the reference. -/
theorem density_mean {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    [DiscreteMeasurableSpace Z] [DiscreteMeasurableSpace W] [Countable Z] [Countable W]
    (Q : Measure (Z × W)) [IsProbabilityMeasure Q] (β : Measure W) (z : Z) :
    ∫⁻ w, Q {(z,w)} / (Q.fst {z} * β {w}) ∂β ≤ 1 := by
  have hq : Q.fst {z} = ∑' w, Q {(z,w)} := by
    rw [Measure.fst_apply (measurableSet_singleton z),
      show (Prod.fst ⁻¹' {z} : Set (Z × W)) = ⋃ w, {(z,w)} by ext ⟨a,b⟩; simp [eq_comm],
      measure_iUnion (fun a b hab => by simpa [Function.onFun] using hab)
        fun _ => measurableSet_singleton _]
  rw [lintegral_countable']
  calc _ ≤ ∑' w, Q {(z,w)} / Q.fst {z} := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        by_cases h0 : β {w} = 0
        · simp [h0]
        by_cases h1 : β {w} = ∞
        · by_cases h2 : Q.fst {z} = 0
          · have : Q {(z,w)} = 0 := le_antisymm ((ENNReal.le_tsum w).trans (hq ▸ h2).le) zero_le
            simp [this]
          · simp [h1, ENNReal.mul_top h2]
        · rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inr h1) (Or.inr h0)]
          refine le_of_eq ?_
          calc _ = (Q.fst {z})⁻¹ * Q {(z,w)} * ((β {w})⁻¹ * β {w}) := by ring
            _ = _ := by rw [ENNReal.inv_mul_cancel h0 h1, mul_one]
    _ = (∑' w, Q {(z,w)}) / Q.fst {z} := by simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
    _ ≤ 1 := by rw [← hq]; exact ENNReal.div_self_le_one

end CriticalFK.P1400
