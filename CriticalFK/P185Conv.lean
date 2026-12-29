import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Tactic.LinearCombination

/-! The recurrence behind the weak Spitzer identity, as an identity of finite
measures: `n ν_n = ∑_{k=1}^n (μ^{*k} on [0,∞)) * ν_{n-k}`, where `ν_n` is the law of
the partial sum on the event that all partial sums up to `n` are nonnegative. -/

noncomputable section
open Set MeasureTheory Finset
open scoped ENNReal MeasureTheory
namespace CriticalFK.P185

/-- Law of the walk killed as soon as it is outside `s`. -/
def killed (μ : Measure ℝ) (s : Set ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => (killed μ s n ∗ μ).restrict s

/-- Law of the first negative value, at time `n`. -/
def exitLaw (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => 0
  | n + 1 => (killed μ (Ici 0) n ∗ μ).restrict (Ici 0)ᶜ

/-- The `n`-fold convolution power on `s`, for `n ≥ 1`; zero for `n = 0`. -/
def powOn (μ : Measure ℝ) (s : Set ℝ) : ℕ → Measure ℝ
  | 0 => 0
  | n + 1 => (killed μ univ (n + 1)).restrict s

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

instance (s : Set ℝ) (n : ℕ) : IsFiniteMeasure (killed μ s n) := by
  induction n with
  | zero => unfold killed; infer_instance
  | succ n ih => unfold killed; infer_instance

instance (n : ℕ) : IsFiniteMeasure (exitLaw μ n) := by
  cases n <;> unfold exitLaw <;> infer_instance

instance (s : Set ℝ) (n : ℕ) : IsFiniteMeasure (powOn μ s n) := by
  cases n <;> unfold powOn <;> infer_instance

/-! ### Characteristic functions of finite sums -/

lemma integrable_char (m : Measure ℝ) [IsFiniteMeasure m] (t : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) m := by
  refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

lemma cf_add (m m' : Measure ℝ) [IsFiniteMeasure m] [IsFiniteMeasure m'] (t : ℝ) :
    charFun (m + m') t = charFun m t + charFun m' t := by
  simp only [charFun_apply_real]
  exact integral_add_measure (integrable_char m t) (integrable_char m' t)

lemma cf_split (m : Measure ℝ) [IsFiniteMeasure m] (t : ℝ) :
    charFun (m.restrict (Ici 0)) t + charFun (m.restrict (Ici 0)ᶜ) t = charFun m t := by
  rw [← cf_add, Measure.restrict_add_restrict_compl measurableSet_Ici]

lemma finite_sum {ι : Type*} (s : Finset ι) (m : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (m i)] : IsFiniteMeasure (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; infer_instance
  | insert a s ha ih => rw [Finset.sum_insert ha]; infer_instance

lemma cf_sum {ι : Type*} (s : Finset ι) (m : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (m i)] (t : ℝ) :
    charFun (∑ i ∈ s, m i) t = ∑ i ∈ s, charFun (m i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have := finite_sum s m
    rw [Finset.sum_insert ha, Finset.sum_insert ha, cf_add, ih]

/-! ### The algebra, for one frequency -/

open PowerSeries in
lemma algebra_step (u d a b : ℕ → ℂ) (m : ℂ) (u0 : u 0 = 1) (d0 : d 0 = 0)
    (a0 : a 0 = 0) (b0 : b 0 = 0) (hu : ∀ n, u (n + 1) + d (n + 1) = u n * m)
    (ha : ∀ n, a (n + 1) + b (n + 1) = m ^ (n + 1)) (n : ℕ)
    (ih : (n : ℂ) * u n = ∑ x ∈ antidiagonal n, a x.1 * u x.2) :
    ((n + 1 : ℕ) : ℂ) * u (n + 1) + ((n + 1 : ℕ) : ℂ) * d (n + 1)
        + ∑ x ∈ antidiagonal (n + 1), b x.1 * d x.2 =
      ∑ x ∈ antidiagonal (n + 1), a x.1 * u x.2 + b (n + 1) := by
  let T : PowerSeries ℂ := C m * X
  let U := PowerSeries.mk u
  let D := PowerSeries.mk d
  let A := PowerSeries.mk a
  let B := PowerSeries.mk b
  let U' := PowerSeries.mk fun n => (n : ℂ) * u n
  let D' := PowerSeries.mk fun n => (n : ℂ) * d n
  have cT (F : PowerSeries ℂ) (k : ℕ) : coeff (k + 1) (F * T) = coeff k F * m := by
    simp only [T]; rw [← mul_assoc, coeff_succ_mul_X, coeff_mul_C]
  have cT0 (F : PowerSeries ℂ) : coeff 0 (F * T) = 0 := by
    simp only [T]; rw [← mul_assoc, coeff_zero_mul_X]
  have h1 : U + D = 1 + U * T := by
    ext k
    cases k with
    | zero => rw [map_add, map_add, cT0]; simp [U, D, u0, d0]
    | succ k => rw [map_add, map_add, cT]; simp [U, D, hu, coeff_one]
  have h2 : A + B = T + (A + B) * T := by
    ext k
    rcases k with _ | _ | k
    · rw [map_add, map_add, cT0]; simp [A, B, T, a0, b0]
    · rw [map_add, map_add, cT]
      have := ha 0
      simp [A, B, T, a0, b0] at this ⊢
      exact this
    · rw [map_add, map_add, cT]
      have h := ha k
      have h' := ha (k + 1)
      simp only [A, B, T, map_add, coeff_mk, coeff_C_mul, coeff_X] at h h' ⊢
      rw [h', h]; simp [pow_succ]
  have h3 : U' + D' = U' * T + U * T := by
    ext k
    cases k with
    | zero => rw [map_add, map_add, cT0, cT0]; simp [U', D']
    | succ k =>
      rw [map_add, map_add, cT, cT]
      simp only [U', D', U, coeff_mk]
      have := hu k
      push_cast
      linear_combination ((k : ℂ) + 1) * this
  have key : U' + D' + B * D - A * U - B = (U' - A * U) * T := by
    linear_combination h3 - U * h2 + B * h1
  have := congrArg (coeff (n + 1)) key
  rw [cT] at this
  simp only [map_add, map_sub, coeff_mul, U', D', A, B, D, U, coeff_mk] at this
  rw [ih, sub_self, zero_mul] at this
  linear_combination this

/-! ### Supports -/

lemma restrict_nonneg {m : Measure ℝ} (h : ∀ᵐ x ∂m, 0 ≤ x) : m.restrict (Ici 0) = m :=
  Measure.restrict_eq_self_of_ae_mem h

lemma restrict_neg {m : Measure ℝ} (h : ∀ᵐ x ∂m, x < 0) : m.restrict (Ici 0) = 0 := by
  rw [Measure.restrict_eq_zero]
  refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h)
  simpa using hx

lemma ae_conv {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m'] {p q r : ℝ → Prop}
    (hr : MeasurableSet {x | r x}) (h : ∀ᵐ x ∂m, p x) (h' : ∀ᵐ x ∂m', q x)
    (H : ∀ x y, p x → q y → r (x + y)) : ∀ᵐ x ∂(m ∗ m'), r x := by
  unfold Measure.conv
  rw [ae_map_iff (by fun_prop) hr]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h'] with z h1 h2 using H _ _ h1 h2

omit [IsProbabilityMeasure μ] in
lemma killed_nonneg (n : ℕ) : ∀ᵐ x ∂(killed μ (Ici 0) n), 0 ≤ x := by
  cases n with
  | zero => unfold killed; rw [ae_dirac_iff measurableSet_Ici]
  | succ n => unfold killed; exact ae_restrict_mem measurableSet_Ici

omit [IsProbabilityMeasure μ] in
lemma exit_neg (n : ℕ) : ∀ᵐ x ∂(exitLaw μ n), x < 0 := by
  cases n with
  | zero => simp [exitLaw]
  | succ n =>
    unfold exitLaw
    filter_upwards [ae_restrict_mem measurableSet_Ici.compl] with x hx using by simpa using hx

omit [IsProbabilityMeasure μ] in
lemma pow_nonneg' (n : ℕ) : ∀ᵐ x ∂(powOn μ (Ici 0) n), 0 ≤ x := by
  cases n with
  | zero => simp [powOn]
  | succ n => unfold powOn; exact ae_restrict_mem measurableSet_Ici

omit [IsProbabilityMeasure μ] in
lemma pow_neg (n : ℕ) : ∀ᵐ x ∂(powOn μ (Ici 0)ᶜ n), x < 0 := by
  cases n with
  | zero => simp [powOn]
  | succ n =>
    unfold powOn
    filter_upwards [ae_restrict_mem measurableSet_Ici.compl] with x hx using by simpa using hx

/-! ### The recurrence -/

lemma cf_killed_univ (n : ℕ) (t : ℝ) : charFun (killed μ univ n) t = charFun μ t ^ n := by
  induction n with
  | zero => simp [killed]
  | succ n ih => rw [killed, Measure.restrict_univ, charFun_conv, ih, pow_succ]

/-- `n ν_n = ∑ (μ^{*i} on [0,∞)) * ν_j` over `i + j = n`, `i ≥ 1`. -/
theorem recurrence (n : ℕ) :
    ∑ _i ∈ range n, killed μ (Ici 0) n =
      ∑ x ∈ antidiagonal n, powOn μ (Ici 0) x.1 ∗ killed μ (Ici 0) x.2 := by
  induction n with
  | zero => simp [powOn]
  | succ n ih =>
    have hm : ∑ _i ∈ range (n + 1), killed μ (Ici 0) (n + 1)
          + ∑ _i ∈ range (n + 1), exitLaw μ (n + 1)
          + ∑ x ∈ antidiagonal (n + 1), powOn μ (Ici 0)ᶜ x.1 ∗ exitLaw μ x.2 =
        ∑ x ∈ antidiagonal (n + 1), powOn μ (Ici 0) x.1 ∗ killed μ (Ici 0) x.2
          + powOn μ (Ici 0)ᶜ (n + 1) := by
      have := finite_sum (range (n + 1)) fun _ => killed μ (Ici 0) (n + 1)
      have := finite_sum (range (n + 1)) fun _ => exitLaw μ (n + 1)
      have := finite_sum (antidiagonal (n + 1)) fun x => powOn μ (Ici 0)ᶜ x.1 ∗ exitLaw μ x.2
      have := finite_sum (antidiagonal (n + 1))
        fun x => powOn μ (Ici 0) x.1 ∗ killed μ (Ici 0) x.2
      refine Measure.ext_of_charFun (funext fun t => ?_)
      have ih' := congrArg (fun m => charFun m t) ih
      simp only [cf_add, cf_sum, charFun_conv] at ih' ⊢
      simp only [sum_const, card_range, nsmul_eq_mul] at ih' ⊢
      refine algebra_step (fun n => charFun (killed μ (Ici 0) n) t)
        (fun n => charFun (exitLaw μ n) t) (fun n => charFun (powOn μ (Ici 0) n) t)
        (fun n => charFun (powOn μ (Ici 0)ᶜ n) t) (charFun μ t) ?_ ?_ ?_ ?_ ?_ ?_ n ih'
      · simp [killed]
      · simp [exitLaw]
      · simp [powOn]
      · simp [powOn]
      · intro k
        simp only [killed, exitLaw]
        rw [cf_split, charFun_conv]
      · intro k
        simp only [powOn]
        rw [cf_split, cf_killed_univ]
    have hr := congrArg (Measure.restrictₗ (Ici (0 : ℝ))) hm
    simp only [map_add, map_sum, Measure.restrictₗ_apply] at hr
    rw [restrict_nonneg (killed_nonneg μ (n + 1)), restrict_neg (exit_neg μ (n + 1)),
      restrict_neg (pow_neg μ (n + 1)),
      sum_congr rfl fun x _ => restrict_neg (ae_conv (r := fun x => x < 0) measurableSet_Iio
        (pow_neg μ x.1) (exit_neg μ x.2) fun _ _ h h' => add_neg h h'),
      sum_congr rfl fun x _ => restrict_nonneg (ae_conv (r := fun x => 0 ≤ x) measurableSet_Ici
        (pow_nonneg' μ x.1) (killed_nonneg μ x.2) fun _ _ h h' => add_nonneg h h')] at hr
    simpa using hr

/-- The recurrence for the total masses. -/
theorem mass_recurrence (n : ℕ) :
    ((n : ℝ) + 1) * (killed μ (Ici 0) (n + 1)).real univ =
      ∑ x ∈ antidiagonal n, (killed μ univ (x.1 + 1)).real (Ici 0) *
        (killed μ (Ici 0) x.2).real univ := by
  have h := congrArg (fun m => charFun m 0) (recurrence μ (n + 1))
  simp only [cf_sum, charFun_conv] at h
  simp only [charFun_zero, sum_const, card_range, nsmul_eq_mul] at h
  rw [Finset.Nat.sum_antidiagonal_succ] at h
  simp only [powOn, measureReal_restrict_apply MeasurableSet.univ, univ_inter] at h
  simp only [measureReal_zero_apply, Complex.ofReal_zero, zero_mul, zero_add] at h
  exact_mod_cast h

end CriticalFK.P185
