import QuantumZipper.Proofs.ItoLite.OptionalStopping
import MoT.S04B1A

/-! P170: a martingale times an exponential clock. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P170

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {M q : ℝ≥0 → Ω → ℝ}

/-- A bounded factor known at time `r` does not see the later increments. -/
theorem martingale_pull (hM : Martingale M 𝓕 P) {r t : ℝ≥0} (hrt : r ≤ t) {X : Ω → ℝ}
    (hX : StronglyMeasurable[𝓕 r] X) {K : ℝ} (hK : ∀ ω, |X ω| ≤ K) :
    ∫ ω, X ω * M t ω ∂P = ∫ ω, X ω * M r ω ∂P := by
  have h1 : P[X * M t | 𝓕 r] =ᵐ[P] X * P[M t | 𝓕 r] :=
    condExp_stronglyMeasurable_mul_of_bound (𝓕.le r) hX (hM.integrable t) K (ae_of_all _ hK)
  calc ∫ ω, X ω * M t ω ∂P = ∫ ω, (P[X * M t | 𝓕 r]) ω ∂P := (integral_condExp (𝓕.le r)).symm
    _ = ∫ ω, X ω * M r ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [h1, hM.2 r t hrt] with ω a b
      rw [a, Pi.mul_apply, b]

/-- The exponential clock. -/
def clockV (q : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-∫ r in (0 : ℝ)..t, q r.toNNReal ω)

section
variable (hqc : ∀ ω, Continuous (q · ω)) (hqm : ∀ t, Measurable[𝓕 t] (q t)) (hq0 : ∀ t ω, 0 ≤ q t ω)
include hqc

theorem continuous_q (ω : Ω) : Continuous fun r : ℝ => q r.toNNReal ω :=
  (hqc ω).comp continuous_real_toNNReal

theorem continuous_clockV (ω : Ω) : Continuous fun t : ℝ≥0 => clockV q t ω :=
  Real.continuous_exp.comp ((intervalIntegral.continuous_primitive
    (fun _ _ => (continuous_q hqc ω).intervalIntegrable _ _) 0).comp NNReal.continuous_coe).neg

include hqm in
theorem measurable_clockV (t : ℝ≥0) : Measurable[𝓕 t] (clockV q t) :=
  Real.measurable_exp.comp (MoT.S04B1.measurable_integral_path
    (fun r hr => (hqm r).mono (𝓕.mono hr) le_rfl) hqc 0 zero_le).neg

omit hqc in
include hq0 in
theorem clockV_mem (t : ℝ≥0) (ω : Ω) : |clockV q t ω| ≤ 1 := by
  rw [clockV, Real.abs_exp, Real.exp_le_one_iff, neg_nonpos]
  exact intervalIntegral.integral_nonneg t.coe_nonneg fun r _ => hq0 _ _

theorem clockV_sub (ω : Ω) {s t : ℝ≥0} :
    ∫ r in (s : ℝ)..t, q r.toNNReal ω * clockV q r.toNNReal ω = clockV q s ω - clockV q t ω := by
  have h := continuous_q hqc ω
  have hd (r : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-∫ y in (0 : ℝ)..x, q y.toNNReal ω))
      (Real.exp (-∫ y in (0 : ℝ)..r, q y.toNNReal ω) * -q r.toNNReal ω) r :=
    (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
      (h.stronglyMeasurableAtFilter _ _) h.continuousAt).neg.exp
  have hc : Continuous fun r : ℝ => Real.exp (-∫ y in (0 : ℝ)..r, q y.toNNReal ω) :=
    Real.continuous_exp.comp (intervalIntegral.continuous_primitive
      (fun _ _ => h.intervalIntegrable _ _) 0).neg
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (s : ℝ)) (b := t)
    (fun r _ => hd r) ((hc.mul h.neg).intervalIntegrable _ _)
  have h2 : ∫ r in (s : ℝ)..t, q r.toNNReal ω * clockV q r.toNNReal ω =
      -∫ r in (s : ℝ)..t, Real.exp (-∫ y in (0 : ℝ)..r, q y.toNNReal ω) * -q r.toNNReal ω := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hr0 : 0 ≤ r := by
      rcases le_total (s : ℝ) t with hst | hst
      · rw [uIcc_of_le hst] at hr; exact s.coe_nonneg.trans hr.1
      · rw [uIcc_of_ge hst] at hr; exact t.coe_nonneg.trans hr.1
    simp only [clockV, Real.coe_toNNReal _ hr0]; ring
  rw [h2, h1]; simp only [clockV]; ring

end

/-- **A martingale times its clock.** -/
theorem martingale_clock (hM : Martingale M 𝓕 P) (hMc : ∀ ω, Continuous (M · ω))
    (hMb : ∀ T : ℝ≥0, ∃ K, ∀ t ≤ T, ∀ ω, |M t ω| ≤ K) (hqc : ∀ ω, Continuous (q · ω))
    (hqm : ∀ t, Measurable[𝓕 t] (q t)) (hq0 : ∀ t ω, 0 ≤ q t ω) {L : ℝ} (hqL : ∀ t ω, q t ω ≤ L) :
    Martingale (fun t ω => clockV q t ω * M t ω +
      ∫ r in (0 : ℝ)..t, q r.toNNReal ω * clockV q r.toNNReal ω * M r.toNNReal ω) 𝓕 P := by
  have hMm (t : ℝ≥0) : Measurable[𝓕 t] (M t) := (hM.1 t).measurable
  have hVc := continuous_clockV hqc
  have hVm := measurable_clockV (𝓕 := 𝓕) hqc hqm
  have hV1 := clockV_mem hq0
  let g : ℝ≥0 → Ω → ℝ := fun r ω => q r ω * clockV q r ω * M r ω
  have hgc (ω : Ω) : Continuous (g · ω) := ((hqc ω).mul (hVc ω)).mul (hMc ω)
  have hgm (r : ℝ≥0) : Measurable[𝓕 r] (g r) := ((hqm r).mul (hVm r)).mul (hMm r)
  have hIm (t : ℝ≥0) : Measurable[𝓕 t] fun ω => ∫ r in (0 : ℝ)..t, g r.toNNReal ω :=
    MoT.S04B1.measurable_integral_path (fun r hr => (hgm r).mono (𝓕.mono hr) le_rfl) hgc 0 zero_le
  have hL (ω : Ω) : 0 ≤ L := (hq0 0 ω).trans (hqL 0 ω)
  have hqV (r : ℝ≥0) (ω : Ω) : |q r ω * clockV q r ω| ≤ L := by
    rw [abs_mul, abs_of_nonneg (hq0 r ω)]
    calc _ ≤ L * 1 := mul_le_mul (hqL r ω) (hV1 r ω) (abs_nonneg _) (hL ω)
      _ = L := mul_one L
  have hNm (t : ℝ≥0) : Measurable[𝓕 t] fun ω => clockV q t ω * M t ω + ∫ r in (0 : ℝ)..t, g r.toNNReal ω :=
    ((hVm t).mul (hMm t)).add (hIm t)
  refine QuantumZipper.ItoLite.martingale_of_setIntegral_eq_nnreal
    (fun t => (hNm t).stronglyMeasurable) (fun t => ?_) fun s t hst A hA => ?_
  · obtain ⟨K, hK⟩ := hMb t
    refine Integrable.of_bound ((hNm t).mono (𝓕.le t) le_rfl).aestronglyMeasurable (K + L * K * t)
      (ae_of_all _ fun ω => ?_)
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK t le_rfl ω)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ 1 * K := mul_le_mul (hV1 t ω) (hK t le_rfl ω) (abs_nonneg _) zero_le_one
        _ = K := one_mul K
    · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ)) (C := L * K)
        (f := fun r => g r.toNNReal ω) (fun r hr => by
          rw [uIoc_of_le t.coe_nonneg] at hr
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hqV _ ω) (hK _ (Real.toNNReal_le_iff_le_coe.2 hr.2) ω) (abs_nonneg _) (hL ω))
      rwa [sub_zero, abs_of_nonneg t.coe_nonneg] at this
  · obtain ⟨K, hK⟩ := hMb t
    have hAm : MeasurableSet A := 𝓕.le s A hA
    -- pathwise identity
    have hp (ω : Ω) : (clockV q t ω * M t ω + ∫ r in (0 : ℝ)..t, g r.toNNReal ω) -
        (clockV q s ω * M s ω + ∫ r in (0 : ℝ)..s, g r.toNNReal ω) =
        clockV q s ω * (M t ω - M s ω) +
          ∫ r in (s : ℝ)..t, q r.toNNReal ω * clockV q r.toNNReal ω * (M r.toNNReal ω - M t ω) := by
      have hc1 : Continuous fun r : ℝ => g r.toNNReal ω := (hgc ω).comp continuous_real_toNNReal
      have hc2 : Continuous fun r : ℝ => q r.toNNReal ω * clockV q r.toNNReal ω :=
        ((hqc ω).mul (hVc ω)).comp continuous_real_toNNReal
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc1.intervalIntegrable 0 s) (hc1.intervalIntegrable s t)
      have h2 : ∫ r in (s : ℝ)..t, q r.toNNReal ω * clockV q r.toNNReal ω * (M r.toNNReal ω - M t ω) =
          (∫ r in (s : ℝ)..t, g r.toNNReal ω) - (clockV q s ω - clockV q t ω) * M t ω := by
        have hc3 : Continuous fun r : ℝ => q r.toNNReal ω * clockV q r.toNNReal ω * M t ω :=
          hc2.mul continuous_const
        rw [← clockV_sub hqc ω, ← intervalIntegral.integral_mul_const,
          ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
            (hc3.intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun r _ => ?_
        simp only [g]; ring
      rw [h2, ← h1]; ring
    let one : Ω → ℝ := A.indicator fun _ => 1
    have hone (r : ℝ≥0) (hr : s ≤ r) : Measurable[𝓕 r] one := measurable_const.indicator (𝓕.mono hr A hA)
    have hone1 (ω : Ω) : |one ω| ≤ 1 := by
      by_cases hω : ω ∈ A <;> simp [one, hω]
    have hsetA (f : Ω → ℝ) : ∫ ω in A, f ω ∂P = ∫ ω, one ω * f ω ∂P := by
      rw [← integral_indicator hAm]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      by_cases hω : ω ∈ A <;> simp [one, hω]
    have hMt (r : ℝ≥0) (hr : r ≤ t) : Integrable (M r) P := hM.integrable r
    have hbd (X : Ω → ℝ) (hX : Measurable X) (k : ℝ) (hk : ∀ ω, |X ω| ≤ k) (r : ℝ≥0) :
        Integrable (fun ω => X ω * M r ω) P :=
      (hM.integrable r).bdd_mul hX.aestronglyMeasurable (ae_of_all _ hk)
    -- the first part
    have i1 : ∫ ω, one ω * (clockV q s ω * (M t ω - M s ω)) ∂P = 0 := by
      have hX : Measurable[𝓕 s] fun ω => one ω * clockV q s ω := (hone s le_rfl).mul (hVm s)
      have hXb (ω : Ω) : |one ω * clockV q s ω| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ (hone1 ω) (abs_nonneg _) (hV1 s ω)
      have h := martingale_pull hM hst hX.stronglyMeasurable hXb
      have hXm := hX.mono (𝓕.le s) le_rfl
      calc _ = ∫ ω, (one ω * clockV q s ω * M t ω - one ω * clockV q s ω * M s ω) ∂P :=
            integral_congr_ae (ae_of_all _ fun ω => by ring)
        _ = _ := by rw [integral_sub (hbd _ hXm 1 hXb t) (hbd _ hXm 1 hXb s), h, sub_self]
    -- the second part
    have hu : Measurable (Function.uncurry fun (r : ℝ) (ω : Ω) =>
        one ω * (q r.toNNReal ω * clockV q r.toNNReal ω * (M r.toNNReal ω - M t ω))) := by
      have hj : Measurable (Function.uncurry fun (r : ℝ) (ω : Ω) =>
          q r.toNNReal ω * clockV q r.toNNReal ω * (M r.toNNReal ω - M t ω)) := by
        refine measurable_uncurry_of_continuous_of_measurable (fun ω => ?_) fun r => ?_
        · exact (((hqc ω).mul (hVc ω)).mul ((hMc ω).sub continuous_const)).comp continuous_real_toNNReal
        · exact (((hqm _).mul (hVm _)).mono (𝓕.le _) le_rfl).mul
            (((hMm _).mono (𝓕.le _) le_rfl).sub ((hMm t).mono (𝓕.le _) le_rfl))
      exact (((hone s le_rfl).mono (𝓕.le s) le_rfl).comp measurable_snd).mul hj
    have i2 : ∫ ω, one ω * (∫ r in (s : ℝ)..t,
        q r.toNNReal ω * clockV q r.toNNReal ω * (M r.toNNReal ω - M t ω)) ∂P = 0 := by
      have hsw : ∫ ω, one ω * (∫ r in (s : ℝ)..t,
          q r.toNNReal ω * clockV q r.toNNReal ω * (M r.toNNReal ω - M t ω)) ∂P =
          ∫ ω, (∫ r in Ioc (s : ℝ) t, one ω *
            (q r.toNNReal ω * clockV q r.toNNReal ω * (M r.toNNReal ω - M t ω))) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        dsimp only
        rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hst), ← integral_const_mul]
      rw [hsw, integral_integral_swap]
      · rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Ioc fun r hr => ?_, integral_zero]
        have hr0 : 0 ≤ r := s.coe_nonneg.trans hr.1.le
        have hsr : s ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le hr0).2 hr.1.le
        have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
        have hX : Measurable[𝓕 r.toNNReal] fun ω => one ω * (q r.toNNReal ω * clockV q r.toNNReal ω) :=
          (hone _ hsr).mul ((hqm _).mul (hVm _))
        have hXb (ω : Ω) : |one ω * (q r.toNNReal ω * clockV q r.toNNReal ω)| ≤ L := by
          rw [abs_mul]
          calc _ ≤ 1 * L := mul_le_mul (hone1 ω) (hqV _ ω) (abs_nonneg _) zero_le_one
            _ = L := one_mul L
        have h := martingale_pull hM hrt hX.stronglyMeasurable hXb
        have hXm := hX.mono (𝓕.le _) le_rfl
        calc _ = ∫ ω, (one ω * (q r.toNNReal ω * clockV q r.toNNReal ω) * M r.toNNReal ω -
              one ω * (q r.toNNReal ω * clockV q r.toNNReal ω) * M t ω) ∂P :=
              integral_congr_ae (ae_of_all _ fun ω => by ring)
          _ = _ := by rw [integral_sub (hbd _ hXm L hXb _) (hbd _ hXm L hXb t), h, sub_self]
      · have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc (s : ℝ) t)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        have hu' := hu.comp measurable_swap
        refine Integrable.of_bound (C := L * (K + K)) hu'.aestronglyMeasurable ?_
        have hae : ∀ᵐ x ∂P.prod ((volume : Measure ℝ).restrict (Ioc (s : ℝ) t)), x.2 ∈ Ioc (s : ℝ) t :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
        filter_upwards [hae] with x hx
        have h1 : |M x.2.toNNReal x.1 - M t x.1| ≤ K + K := (abs_sub _ _).trans
          (add_le_add (hK _ (Real.toNNReal_le_iff_le_coe.2 hx.2) _) (hK t le_rfl _))
        change |one x.1 * (q x.2.toNNReal x.1 * clockV q x.2.toNNReal x.1 *
          (M x.2.toNNReal x.1 - M t x.1))| ≤ _
        rw [abs_mul, abs_mul]
        calc _ ≤ 1 * (L * (K + K)) := mul_le_mul (hone1 _)
              (mul_le_mul (hqV _ _) h1 (abs_nonneg _) (hL x.1)) (by positivity) zero_le_one
          _ = _ := one_mul _
    -- together
    have iN (r : ℝ≥0) (hr : r ≤ t) :
        Integrable (fun ω => clockV q r ω * M r ω + ∫ x in (0 : ℝ)..r, g x.toNNReal ω) P := by
      refine Integrable.of_bound ((hNm r).mono (𝓕.le r) le_rfl).aestronglyMeasurable (K + L * K * r)
        (ae_of_all _ fun ω => ?_)
      have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK t le_rfl ω)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Real.norm_eq_abs, abs_mul]
        calc _ ≤ 1 * K := mul_le_mul (hV1 r ω) (hK r hr ω) (abs_nonneg _) zero_le_one
          _ = K := one_mul K
      · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (r : ℝ)) (C := L * K)
          (f := fun r => g r.toNNReal ω) (fun x hx => by
            rw [uIoc_of_le r.coe_nonneg] at hx
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hqV _ ω) (hK _ ((Real.toNNReal_le_iff_le_coe.2 hx.2).trans hr) ω)
              (abs_nonneg _) (hL ω))
        rwa [sub_zero, abs_of_nonneg r.coe_nonneg] at this
    have iT (r : ℝ≥0) (hr : r ≤ t) : Integrable (fun ω => one ω *
        (clockV q r ω * M r ω + ∫ x in (0 : ℝ)..r, g x.toNNReal ω)) P :=
      (iN r hr).bdd_mul ((hone s le_rfl).mono (𝓕.le s) le_rfl).aestronglyMeasurable (ae_of_all _ hone1)
    have iS : Integrable (fun ω => one ω * (clockV q s ω * (M t ω - M s ω))) P := by
      have hX : Measurable fun ω => one ω * clockV q s ω :=
        ((hone s le_rfl).mul (hVm s)).mono (𝓕.le s) le_rfl
      have hXb (ω : Ω) : |one ω * clockV q s ω| ≤ 1 := by
        rw [abs_mul]
        calc _ ≤ 1 * 1 := mul_le_mul (hone1 ω) (hV1 s ω) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      refine ((hbd _ hX 1 hXb t).sub (hbd _ hX 1 hXb s)).congr (ae_of_all _ fun ω => ?_)
      simp only [Pi.sub_apply]; ring
    have hdiff : ∫ ω, (one ω * (clockV q t ω * M t ω + ∫ r in (0 : ℝ)..t, g r.toNNReal ω) -
        one ω * (clockV q s ω * M s ω + ∫ r in (0 : ℝ)..s, g r.toNNReal ω)) ∂P = 0 := by
      have e (ω : Ω) : one ω * (clockV q t ω * M t ω + ∫ r in (0 : ℝ)..t, g r.toNNReal ω) -
          one ω * (clockV q s ω * M s ω + ∫ r in (0 : ℝ)..s, g r.toNNReal ω) =
          one ω * (clockV q s ω * (M t ω - M s ω)) + one ω * (∫ r in (s : ℝ)..t,
            q r.toNNReal ω * clockV q r.toNNReal ω * (M r.toNNReal ω - M t ω)) := by
        rw [← mul_sub, hp ω, mul_add]
      have iR : Integrable (fun ω => one ω * (∫ r in (s : ℝ)..t,
            q r.toNNReal ω * clockV q r.toNNReal ω * (M r.toNNReal ω - M t ω))) P := by
        refine (((iT t le_rfl).sub (iT s hst)).sub iS).congr (ae_of_all _ fun ω => ?_)
        simp only [Pi.sub_apply]
        rw [e ω]; ring
      rw [integral_congr_ae (ae_of_all _ e), integral_add iS iR, i1, i2, add_zero]
    rw [integral_sub (iT t le_rfl) (iT s hst), sub_eq_zero] at hdiff
    change ∫ ω in A, (clockV q s ω * M s ω + ∫ r in (0 : ℝ)..s, g r.toNNReal ω) ∂P =
      ∫ ω in A, (clockV q t ω * M t ω + ∫ r in (0 : ℝ)..t, g r.toNNReal ω) ∂P
    rw [hsetA, hsetA]
    exact hdiff.symm

end CriticalFK.P170
