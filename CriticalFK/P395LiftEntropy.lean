import CriticalFK.P395Lift

/-! P395: `U10_3_liftEntropy` (pp.181–182). -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter InformationTheory CriticalFK.S20
open scoped ENNReal Topology
namespace CriticalFK.P395

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  [Countable A] [MeasurableSingletonClass A]
  {P : Measure X} {E : Set X} {bad : X → Finset A} {candidates : Finset A} {d : ℕ}

open Classical in
/-- The density of the lift against independent uniform candidate addresses. -/
def refDensity (P : Measure X) (E : Set X) (bad : X → Finset A) (candidates : Finset A) (d : ℕ)
    (z : X × (Fin d → A)) : ℝ≥0∞ :=
  if z.1 ∈ E ∧ ∀ i, z.2 i ∈ bad z.1
    then (P E)⁻¹ * ((candidates.card : ℝ≥0∞) / (bad z.1).card) ^ d else 0

theorem measurable_refDensity (hE : MeasurableSet E)
    (hbad : ∀ a, MeasurableSet {x | a ∈ bad x}) :
    Measurable (refDensity P E bad candidates d) := by
  classical
  unfold refDensity
  exact Measurable.ite (measurableSet_support hE hbad)
    ((measurable_comp_bad hbad fun s =>
      (P E)⁻¹ * ((candidates.card : ℝ≥0∞) / s.card) ^ d).comp measurable_fst) measurable_const

theorem lift_eq_ref [IsProbabilityMeasure P] (hE : MeasurableSet E)
    (hbad : ∀ a, MeasurableSet {x | a ∈ bad x}) (hc : candidates.Nonempty)
    (hsub : ∀ x, bad x ⊆ candidates) (hPE : P E ≠ 0) :
    badAddressLift P E bad d =
      (addressReference P candidates d).withDensity (refDensity P E bad candidates d) := by
  classical
  have hg : Measurable (tupleDensity candidates d) := Measurable.of_discrete
  rw [lift_eq_withDensity hE hbad hPE, addressReference, tupleUniform_eq,
    prod_withDensity_right hg,
    ← withDensity_mul _ (f := fun z : X × (Fin d → A) => tupleDensity candidates d z.2)
      (hg.comp measurable_snd) (measurable_refDensity hE hbad)]
  congr 1
  funext z
  change _ = tupleDensity candidates d z.2 * refDensity P E bad candidates d z
  unfold liftDensity refDensity tupleDensity
  split_ifs with h1 h2 h2
  · have hM0 : ((candidates.card : ℝ≥0∞)) ^ d ≠ 0 :=
      pow_ne_zero _ (by simpa using hc.ne_empty)
    have hMt : ((candidates.card : ℝ≥0∞)) ^ d ≠ ∞ := ENNReal.pow_ne_top (by simp)
    rw [ENNReal.mul_inv (Or.inl hPE) (Or.inl (measure_ne_top _ _)), div_eq_mul_inv, mul_pow,
      ENNReal.inv_pow, mul_left_comm, ← mul_assoc _ (_ ^ d), ENNReal.inv_mul_cancel hM0 hMt,
      one_mul]
  · exact absurd (fun i => hsub _ (h1.2 i)) h2
  · rw [mul_zero]
  · rw [mul_zero]

theorem U10_3_liftEntropy_of : CriticalFK.S20.U10_3_liftEntropy := by
  classical
  intro X A _ _ _ _ P _ E bad candidates d h hE hbad hc hsub hne hh hPE
  have hPE0 : P E ≠ 0 := ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos _)) hPE)
  have hPEt : P E ≠ ∞ := measure_ne_top _ _
  have hPEr : 0 < (P E).toReal := ENNReal.toReal_pos hPE0 hPEt
  have i1 : IsProbabilityMeasure (badAddressLift P E bad d) := lift_prob hE hbad hne hPE0
  have i2 : IsProbabilityMeasure (tupleUniform candidates d) := tupleUniform_prob hc d
  have i3 : IsProbabilityMeasure (addressReference P candidates d) := by
    unfold addressReference; infer_instance
  have hrm := measurable_refDensity (P := P) (candidates := candidates) (d := d) hE hbad
  have heq := lift_eq_ref (d := d) hE hbad hc hsub hPE0
  have hac : badAddressLift P E bad d ≪ addressReference P candidates d := by
    rw [heq]; exact withDensity_absolutelyContinuous _ _
  have hsup := lift_support (d := d) hE hbad hPE0
  have hrn : (badAddressLift P E bad d).rnDeriv (addressReference P candidates d)
      =ᵐ[badAddressLift P E bad d] refDensity P E bad candidates d := by
    refine hac.ae_le ?_
    have := Measure.rnDeriv_withDensity (addressReference P candidates d) hrm
    rwa [← heq] at this
  set lg : X × (Fin d → A) → ℝ :=
    fun z => Real.log ((candidates.card : ℝ) / (bad z.1).card) with hlg
  have hM : (0 : ℝ) < candidates.card := by exact_mod_cast hc.card_pos
  -- the logarithm of the density
  have hllr : llr (badAddressLift P E bad d) (addressReference P candidates d)
      =ᵐ[badAddressLift P E bad d] fun z => Real.log (1 / (P E).toReal) + d * lg z := by
    filter_upwards [hrn, hsup] with z hz hs
    have hK : (0 : ℝ) < (bad z.1).card := by exact_mod_cast (hne _ hs.1).card_pos
    simp only [llr, hz, refDensity, hlg]
    rw [ite_eq_left hs, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, one_div]
  have hlgb : ∀ᵐ z ∂badAddressLift P E bad d, 0 ≤ lg z ∧ lg z ≤ Real.log candidates.card := by
    filter_upwards [hsup] with z hs
    have hK : (1 : ℝ) ≤ (bad z.1).card := by exact_mod_cast (hne _ hs.1).card_pos
    have hKM : ((bad z.1).card : ℝ) ≤ candidates.card := by
      exact_mod_cast Finset.card_le_card (hsub z.1)
    have hK0 : (0 : ℝ) < (bad z.1).card := by linarith
    exact ⟨Real.log_nonneg ((one_le_div hK0).2 hKM),
      Real.log_le_log (by positivity) (div_le_self hM.le hK)⟩
  have hlgm : Measurable lg :=
    (measurable_comp_bad hbad fun s => Real.log ((candidates.card : ℝ) / s.card)).comp
      measurable_fst
  have hlgi : Integrable lg (badAddressLift P E bad d) := by
    refine Integrable.of_bound hlgm.aestronglyMeasurable (Real.log candidates.card) ?_
    filter_upwards [hlgb] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]; exact hz.2
  have hint : Integrable (llr (badAddressLift P E bad d) (addressReference P candidates d))
      (badAddressLift P E bad d) :=
    (integrable_congr hllr).2 ((integrable_const _).add (hlgi.const_mul _))
  have hmain : klDiv (badAddressLift P E bad d) (addressReference P candidates d) =
      ENNReal.ofReal (Real.log (1 / (P E).toReal) + d *
        ∫ z, lg z ∂badAddressLift P E bad d) := by
    rw [klDiv_of_ac_of_integrable hac hint, integral_congr_ae hllr,
      integral_add (integrable_const _) (hlgi.const_mul _), integral_const_mul]
    simp
  refine ⟨hmain, ?_⟩
  change klDiv _ _ ≤ _
  rw [hmain]
  refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
  · have h1 : Real.exp (-h) ≤ (P E).toReal := (ENNReal.ofReal_le_iff_le_toReal hPEt).1 hPE
    have h2 := (Real.le_log_iff_exp_le hPEr).2 h1
    rw [one_div, Real.log_inv]; linarith
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
    have h3 := integral_mono_ae hlgi (integrable_const (Real.log candidates.card))
      (hlgb.mono fun z hz => hz.2)
    simpa using h3

end CriticalFK.P395
