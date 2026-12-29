import CriticalFK.P185Conv
import Mathlib.Tactic.LinearCombination

/-! The Spitzer recurrence for the running maximum, as an identity of finite
measures: `n ρ_n = ∑_{k=1}^n P(μ^{*k}) * ρ_{n-k}`, where `ρ_n` is the law of
`max_{k ≤ n} S_k` and `P` is the image under `x ↦ max 0 x`. -/

noncomputable section
open Set MeasureTheory Finset
open scoped ENNReal MeasureTheory
namespace CriticalFK.P34
open P185

/-- Law of the maximum of the walk up to time `n` (Lindley recursion). -/
def maxLaw (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => (μ ∗ maxLaw μ n).map (max 0)

/-- The part below zero in the Lindley recursion. -/
def lowLaw (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => 0
  | n + 1 => (μ ∗ maxLaw μ n).map (min 0)

def posPow (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => 0
  | n + 1 => (killed μ univ (n + 1)).map (max 0)

def negPow (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => 0
  | n + 1 => (killed μ univ (n + 1)).map (min 0)

lemma meas_max : Measurable (max (0 : ℝ)) := measurable_const.max measurable_id
lemma meas_min : Measurable (min (0 : ℝ)) := measurable_const.min measurable_id

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

instance (n : ℕ) : IsProbabilityMeasure (maxLaw μ n) := by
  induction n with
  | zero => unfold maxLaw; infer_instance
  | succ n ih =>
    unfold maxLaw
    exact (Measure.isProbabilityMeasure_map_iff meas_max.aemeasurable).2 inferInstance

instance (n : ℕ) : IsFiniteMeasure (lowLaw μ n) := by
  cases n <;> unfold lowLaw <;> infer_instance

instance (n : ℕ) : IsProbabilityMeasure (killed μ univ n) := by
  induction n with
  | zero => unfold killed; infer_instance
  | succ n ih => unfold killed; rw [Measure.restrict_univ]; infer_instance

instance (n : ℕ) : IsFiniteMeasure (posPow μ n) := by
  cases n <;> unfold posPow <;> infer_instance

instance (n : ℕ) : IsFiniteMeasure (negPow μ n) := by
  cases n <;> unfold negPow <;> infer_instance

lemma cf_max_min (m : Measure ℝ) [IsProbabilityMeasure m] (t : ℝ) :
    charFun (m.map (max 0)) t + charFun (m.map (min 0)) t = charFun m t + 1 := by
  simp only [charFun_apply_real]
  have hc : Continuous fun x : ℝ => Complex.exp (t * x * Complex.I) := by fun_prop
  rw [integral_map meas_max.aemeasurable hc.aestronglyMeasurable,
    integral_map meas_min.aemeasurable hc.aestronglyMeasurable]
  have i1 : Integrable (fun x : ℝ => Complex.exp (t * (max 0 x : ℝ) * Complex.I)) m :=
    (integrable_char (m.map (max 0)) t).comp_measurable meas_max
  have i2 : Integrable (fun x : ℝ => Complex.exp (t * (min 0 x : ℝ) * Complex.I)) m :=
    (integrable_char (m.map (min 0)) t).comp_measurable meas_min
  rw [← integral_add i1 i2]
  have : (1 : ℂ) = ∫ _x : ℝ, (1 : ℂ) ∂m := by simp
  rw [this, ← integral_add (integrable_char m t) (integrable_const _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  rcases le_total 0 x with h | h
  · simp [max_eq_right h, min_eq_left h]
  · simp [max_eq_left h, min_eq_right h, add_comm]

open PowerSeries in
lemma algebra_max (r h a b : ℕ → ℂ) (m : ℂ) (r0 : r 0 = 1) (h0 : h 0 = 0)
    (a0 : a 0 = 0) (b0 : b 0 = 0) (hr : ∀ n, r (n + 1) + h (n + 1) = m * r n + 1)
    (ha : ∀ n, a (n + 1) + b (n + 1) = m ^ (n + 1) + 1) (n : ℕ)
    (ih : (n : ℂ) * r n = ∑ x ∈ antidiagonal n, a x.1 * r x.2) :
    ((n + 1 : ℕ) : ℂ) * r (n + 1) + ((n + 1 : ℕ) : ℂ) * h (n + 1)
        + ∑ x ∈ antidiagonal (n + 1), b x.1 * h x.2 =
      ∑ x ∈ antidiagonal (n + 1), a x.1 * r x.2 + ∑ j ∈ range (n + 1), h j
        + ∑ j ∈ range (n + 2), b j := by
  let T : PowerSeries ℂ := C m * X
  let E : PowerSeries ℂ := PowerSeries.mk fun _ => 1
  let R := PowerSeries.mk r
  let H := PowerSeries.mk h
  let A := PowerSeries.mk a
  let B := PowerSeries.mk b
  let R' := PowerSeries.mk fun n => (n : ℂ) * r n
  let H' := PowerSeries.mk fun n => (n : ℂ) * h n
  let E' := PowerSeries.mk fun n => (n : ℂ)
  have cT (F : PowerSeries ℂ) (k : ℕ) : coeff (k + 1) (F * T) = coeff k F * m := by
    simp only [T]; rw [← mul_assoc, coeff_succ_mul_X, coeff_mul_C]
  have cT0 (F : PowerSeries ℂ) : coeff 0 (F * T) = 0 := by
    simp only [T]; rw [← mul_assoc, coeff_zero_mul_X]
  have cE (F : PowerSeries ℂ) (k : ℕ) : coeff k (F * E) = ∑ j ∈ range (k + 1), coeff j F := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [E]
  have h1 : R + H = R * T + E := by
    ext k
    cases k with
    | zero => rw [map_add, map_add, cT0]; simp [R, H, E, r0, h0]
    | succ k => rw [map_add, map_add, cT]; simp [R, H, E, hr, mul_comm]
  have hE' : E' = E * E * X := by
    ext k
    cases k with
    | zero => rw [coeff_zero_mul_X]; simp [E']
    | succ k => rw [coeff_succ_mul_X, cE]; simp [E', E]
  have h2 : A + B = T + (A + B) * T + E * X - E * X * T := by
    ext k
    rcases k with _ | _ | k
    · rw [map_sub, map_add, map_add, map_add, cT0, cT0, coeff_zero_mul_X]
      simp [A, B, T, a0, b0]
    · rw [map_sub, map_add, map_add, map_add, cT, cT, coeff_succ_mul_X, coeff_zero_mul_X]
      have := ha 0
      simp [A, B, T, E, a0, b0] at this ⊢
      exact this
    · rw [map_sub, map_add, map_add, map_add, cT, cT, coeff_succ_mul_X, coeff_succ_mul_X]
      have h := ha k
      have h' := ha (k + 1)
      simp only [A, B, T, E, map_add, coeff_mk, coeff_C_mul, coeff_X] at h h' ⊢
      rw [h', h]; simp [pow_succ]; ring
  have h3 : R' + H' = R' * T + R * T + E' := by
    ext k
    cases k with
    | zero => rw [map_add, map_add, map_add, cT0, cT0]; simp [R', H', E']
    | succ k =>
      rw [map_add, map_add, map_add, cT, cT]
      simp only [R', H', R, E', coeff_mk]
      have := hr k
      push_cast
      linear_combination ((k : ℂ) + 1) * this
  have key : R' + H' + B * H - A * R - H * E * X - B * E = (R' - A * R) * T := by
    linear_combination h3 + hE' - R * h2 + (B - E * X) * h1
  have := congrArg (coeff (n + 1)) key
  rw [cT] at this
  simp only [map_add, map_sub, coeff_succ_mul_X, cE] at this
  simp only [coeff_mul, R', H', A, B, H, R, coeff_mk] at this
  rw [ih, sub_self, zero_mul] at this
  linear_combination this

/-! ### Supports -/

omit [IsProbabilityMeasure μ] in
lemma ae_map_max (m : Measure ℝ) : ∀ᵐ x ∂(m.map (max 0)), (0 : ℝ) ≤ x :=
  (ae_map_iff meas_max.aemeasurable measurableSet_Ici).2 (ae_of_all _ fun x => le_max_left _ _)

lemma ae_map_min (m : Measure ℝ) : ∀ᵐ x ∂(m.map (min 0)), x ≤ (0 : ℝ) :=
  (ae_map_iff meas_min.aemeasurable measurableSet_Iic).2 (ae_of_all _ fun x => min_le_left _ _)

omit [IsProbabilityMeasure μ] in
lemma maxLaw_nonneg (n : ℕ) : ∀ᵐ x ∂(maxLaw μ n), 0 ≤ x := by
  cases n with
  | zero => unfold maxLaw; rw [ae_dirac_iff measurableSet_Ici]
  | succ n => exact ae_map_max _

omit [IsProbabilityMeasure μ] in
lemma lowLaw_nonpos (n : ℕ) : ∀ᵐ x ∂(lowLaw μ n), x ≤ 0 := by
  cases n with
  | zero => simp [lowLaw]
  | succ n => exact ae_map_min _

omit [IsProbabilityMeasure μ] in
lemma posPow_nonneg (n : ℕ) : ∀ᵐ x ∂(posPow μ n), 0 ≤ x := by
  cases n with
  | zero => simp [posPow]
  | succ n => exact ae_map_max _

omit [IsProbabilityMeasure μ] in
lemma negPow_nonpos (n : ℕ) : ∀ᵐ x ∂(negPow μ n), x ≤ 0 := by
  cases n with
  | zero => simp [negPow]
  | succ n => exact ae_map_min _

lemma restrict_nonpos {m : Measure ℝ} (h : ∀ᵐ x ∂m, x ≤ 0) : m.restrict (Ioi 0) = 0 := by
  rw [Measure.restrict_eq_zero]
  refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h)
  simpa using hx

/-- Two finite measures on `[0,∞)` with the same mass which agree on `(0,∞)`. -/
lemma eq_of_restrict {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : ∀ᵐ x ∂m, 0 ≤ x) (h' : ∀ᵐ x ∂m', 0 ≤ x)
    (hr : m.restrict (Ioi 0) = m'.restrict (Ioi 0)) (hu : m univ = m' univ) : m = m' := by
  have key (n : Measure ℝ) (hn : ∀ᵐ x ∂n, 0 ≤ x) (E : Set ℝ) :
      n E = n (E ∩ Ioi 0) + n (E ∩ {0}) := by
    have h1 : n (E ∩ Iio 0) = 0 :=
      measure_mono_null (fun x hx => by simpa using hx.2) (ae_iff.1 hn)
    rw [← measure_inter_add_sdiff (μ := n) E (measurableSet_Ioi (a := (0 : ℝ)))]
    congr 1
    apply le_antisymm
    · calc n (E \ Ioi 0) ≤ n ((E ∩ {0}) ∪ (E ∩ Iio 0)) := by
            refine measure_mono fun x hx => ?_
            rcases (not_lt.1 (show ¬ (0 : ℝ) < x from hx.2)).eq_or_lt with h | h
            · exact Or.inl ⟨hx.1, h⟩
            · exact Or.inr ⟨hx.1, h⟩
        _ ≤ _ := (measure_union_le _ _).trans (by rw [h1, add_zero])
    · refine measure_mono fun x hx => ⟨hx.1, ?_⟩
      have : x = 0 := hx.2
      simp [this]
  have hI (E : Set ℝ) (hE : MeasurableSet E) : m (E ∩ Ioi 0) = m' (E ∩ Ioi 0) := by
    rw [← Measure.restrict_apply hE, hr, Measure.restrict_apply hE]
  have h0 : m {0} = m' {0} := by
    have a := key m h univ
    have b := key m' h' univ
    rw [hu, b, hI univ .univ] at a
    simp only [Set.univ_inter] at a
    exact ((ENNReal.add_right_inj (measure_ne_top _ _)).1 a).symm
  ext E hE
  rw [key m h, key m' h', hI E hE]
  congr 1
  by_cases h : (0 : ℝ) ∈ E
  · rw [inter_eq_self_of_subset_right (Set.singleton_subset_iff.2 h), h0]
  · rw [show E ∩ {0} = ∅ by ext x; simp only [mem_inter_iff, mem_singleton_iff,
      mem_empty_iff_false, iff_false]; rintro ⟨h1, rfl⟩; exact h h1]
    simp

/-! ### The recurrence -/

/-- `n ρ_n = ∑ P(μ^{*i}) * ρ_j` over `i + j = n`, `i ≥ 1`. -/
theorem max_recurrence (n : ℕ) :
    ∑ _i ∈ range n, maxLaw μ n =
      ∑ x ∈ antidiagonal n, posPow μ x.1 ∗ maxLaw μ x.2 := by
  induction n with
  | zero => simp [posPow]
  | succ n ih =>
    have f1 := finite_sum (range (n + 1)) fun _ => maxLaw μ (n + 1)
    have f2 := finite_sum (range (n + 1)) fun _ => lowLaw μ (n + 1)
    have f3 := finite_sum (antidiagonal (n + 1)) fun x => negPow μ x.1 ∗ lowLaw μ x.2
    have f4 := finite_sum (antidiagonal (n + 1)) fun x => posPow μ x.1 ∗ maxLaw μ x.2
    have f5 := finite_sum (range (n + 1)) fun j => lowLaw μ j
    have f6 := finite_sum (range (n + 2)) fun j => negPow μ j
    have hm : ∑ _i ∈ range (n + 1), maxLaw μ (n + 1)
          + ∑ _i ∈ range (n + 1), lowLaw μ (n + 1)
          + ∑ x ∈ antidiagonal (n + 1), negPow μ x.1 ∗ lowLaw μ x.2 =
        ∑ x ∈ antidiagonal (n + 1), posPow μ x.1 ∗ maxLaw μ x.2
          + ∑ j ∈ range (n + 1), lowLaw μ j + ∑ j ∈ range (n + 2), negPow μ j := by
      refine Measure.ext_of_charFun (funext fun t => ?_)
      have ih' := congrArg (fun m => charFun m t) ih
      simp only [cf_add, cf_sum, charFun_conv] at ih' ⊢
      simp only [sum_const, card_range, nsmul_eq_mul] at ih' ⊢
      refine algebra_max (fun n => charFun (maxLaw μ n) t) (fun n => charFun (lowLaw μ n) t)
        (fun n => charFun (posPow μ n) t) (fun n => charFun (negPow μ n) t)
        (charFun μ t) ?_ ?_ ?_ ?_ ?_ ?_ n ih'
      · simp [maxLaw]
      · simp [lowLaw]
      · simp [posPow]
      · simp [negPow]
      · intro k
        simp only [maxLaw, lowLaw]
        rw [cf_max_min, charFun_conv]
      · intro k
        simp only [posPow, negPow]
        rw [cf_max_min, cf_killed_univ]
    have hr := congrArg (Measure.restrictₗ (Ioi (0 : ℝ))) hm
    simp only [map_add, map_sum, Measure.restrictₗ_apply] at hr
    rw [restrict_nonpos (lowLaw_nonpos μ (n + 1)),
      sum_congr (s₁ := antidiagonal (n + 1)) rfl fun x _ => restrict_nonpos
        (ae_conv (m := negPow μ x.1) (m' := lowLaw μ x.2) (r := fun x => x ≤ 0) measurableSet_Iic
        (negPow_nonpos μ x.1) (lowLaw_nonpos μ x.2) fun _ _ h h' => add_nonpos h h'),
      sum_congr (s₁ := range (n + 1)) (g := fun _ => (0 : Measure ℝ))
        (f := fun j => (lowLaw μ j).restrict (Ioi 0)) rfl
        fun x _ => restrict_nonpos (lowLaw_nonpos μ x),
      sum_congr (s₁ := range (n + 2)) (g := fun _ => (0 : Measure ℝ)) rfl
        fun x _ => restrict_nonpos (negPow_nonpos μ x)] at hr
    simp only [sum_const_zero, add_zero] at hr
    refine eq_of_restrict ?_ ?_ ?_ ?_
    · rw [ae_iff, Measure.finsetSum_apply]
      exact sum_eq_zero fun i _ => ae_iff.1 (maxLaw_nonneg μ (n + 1))
    · rw [ae_iff, Measure.finsetSum_apply]
      exact sum_eq_zero fun x _ => ae_iff.1 (ae_conv (r := fun x => 0 ≤ x) measurableSet_Ici
        (posPow_nonneg μ x.1) (maxLaw_nonneg μ x.2) fun _ _ h h' => add_nonneg h h')
    · have e (s : Finset (ℕ × ℕ)) (m : ℕ × ℕ → Measure ℝ) :
          (∑ x ∈ s, m x).restrict (Ioi 0) = ∑ x ∈ s, (m x).restrict (Ioi 0) := by
        have := map_sum (Measure.restrictₗ (Ioi (0 : ℝ))) m s
        simpa only [Measure.restrictₗ_apply] using this
      have e' (s : Finset ℕ) (m : ℕ → Measure ℝ) :
          (∑ x ∈ s, m x).restrict (Ioi 0) = ∑ x ∈ s, (m x).restrict (Ioi 0) := by
        have := map_sum (Measure.restrictₗ (Ioi (0 : ℝ))) m s
        simpa only [Measure.restrictₗ_apply] using this
      rw [e, e']; exact hr
    · rw [Measure.finsetSum_apply, Measure.finsetSum_apply, Finset.Nat.sum_antidiagonal_succ]
      have p1 (i : ℕ) : IsProbabilityMeasure (posPow μ (i + 1)) := by
        unfold posPow; exact (Measure.isProbabilityMeasure_map_iff meas_max.aemeasurable).2 inferInstance
      simp [posPow]

end CriticalFK.P34
