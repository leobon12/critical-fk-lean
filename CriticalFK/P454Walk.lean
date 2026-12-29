import CriticalFK.P34MaxWalk

/-! P454, step 1: a symmetric walk on the line. `killed κ (Ici 0) n` is the law of the walk at time `n` on the event that it has not
been below zero, `exitLaw κ n` the law of the first negative value. The renewal identity `P (1 - N) = 1` and Spitzer's formula
for the Laplace transforms. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Finset
open scoped ENNReal MeasureTheory
namespace CriticalFK.P454
open P185 P34

/-- Reflected exit law: the overshoot, positive. -/
def ovr (μ : Measure ℝ) (n : ℕ) : Measure ℝ := (exitLaw μ n).map fun x => -x

/-- Laplace transform. -/
def lap (a : ℝ) (m : Measure ℝ) : ℝ := ∫ x, Real.exp (-a * x) ∂m

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

instance (n : ℕ) : IsFiniteMeasure (ovr μ n) := by unfold ovr; infer_instance

open PowerSeries in
lemma algebra_renew (u d u' d' : ℕ → ℂ) (m : ℂ) (u0 : u 0 = 1) (d0 : d 0 = 0) (u0' : u' 0 = 1) (d0' : d' 0 = 0)
    (hu : ∀ n, u (n + 1) + d (n + 1) = u n * m) (hu' : ∀ n, u' (n + 1) + d' (n + 1) = u' n * m) (n : ℕ) :
    u' n + ∑ x ∈ antidiagonal n, u x.1 * d' x.2 = u n + ∑ x ∈ antidiagonal n, u' x.1 * d x.2 := by
  let T : PowerSeries ℂ := C m * X
  have cT (F : PowerSeries ℂ) (k : ℕ) : coeff (k + 1) (F * T) = coeff k F * m := by
    simp only [T]; rw [← mul_assoc, coeff_succ_mul_X, coeff_mul_C]
  have cT0 (F : PowerSeries ℂ) : coeff 0 (F * T) = 0 := by
    simp only [T]; rw [← mul_assoc, coeff_zero_mul_X]
  have aux (u d : ℕ → ℂ) (u0 : u 0 = 1) (d0 : d 0 = 0) (hu : ∀ n, u (n + 1) + d (n + 1) = u n * m) :
      PowerSeries.mk u + PowerSeries.mk d = 1 + PowerSeries.mk u * T := by
    ext k
    cases k with
    | zero => rw [map_add, map_add, cT0]; simp [u0, d0]
    | succ k => rw [map_add, map_add, cT]; simp [hu, coeff_one]
  have h1 := aux u d u0 d0 hu
  have h2 := aux u' d' u0' d0' hu'
  have key : PowerSeries.mk u' + PowerSeries.mk u * PowerSeries.mk d' =
      PowerSeries.mk u + PowerSeries.mk u' * PowerSeries.mk d := by
    linear_combination PowerSeries.mk u * h2 - PowerSeries.mk u' * h1
  have := congrArg (coeff n) key
  simpa only [map_add, coeff_mul, coeff_mk] using this

lemma cf_neg (m : Measure ℝ) (t : ℝ) : charFun (m.map fun x => -x) t = charFun m (-t) := by
  have h : (fun x : ℝ => -x) = fun x => (-1 : ℝ) * x := by funext x; ring
  rw [h, charFun_map_mul]; simp

omit [IsProbabilityMeasure μ] in
lemma over_pos (n : ℕ) : ∀ᵐ x ∂(ovr μ n), 0 < x := by
  unfold ovr
  rw [ae_map_iff (by fun_prop) measurableSet_Ioi]
  exact (exit_neg μ n).mono fun x hx => by simpa using hx

variable {μ}

/-- **Renewal**: the walk which stays above zero is a chain of overshoots. -/
theorem renewal (hs : μ.map (fun x => -x) = μ) (h0 : ∀ n, killed μ (Ici 0) (n + 1) {0} = 0) (n : ℕ) :
    killed μ (Ici 0) (n + 1) = ∑ x ∈ antidiagonal (n + 1), killed μ (Ici 0) x.1 ∗ ovr μ x.2 := by
  let P := killed μ (Ici 0)
  let P' : ℕ → Measure ℝ := fun n => (P n).map fun x => -x
  have fP (n : ℕ) : IsFiniteMeasure (P n) := inferInstanceAs (IsFiniteMeasure (killed μ (Ici 0) n))
  have fP' (n : ℕ) : IsFiniteMeasure (P' n) := by simp only [P']; infer_instance
  have hcf (t : ℝ) : charFun μ (-t) = charFun μ t := by rw [← cf_neg, hs]
  have step (k : ℕ) (t : ℝ) : charFun (P (k + 1)) t + charFun (exitLaw μ (k + 1)) t =
      charFun (P k) t * charFun μ t := by
    simp only [P, killed, exitLaw]; rw [cf_split, charFun_conv]
  have hm : P' (n + 1) + ∑ x ∈ antidiagonal (n + 1), P x.1 ∗ ovr μ x.2 =
      P (n + 1) + ∑ x ∈ antidiagonal (n + 1), P' x.1 ∗ exitLaw μ x.2 := by
    have := finite_sum (antidiagonal (n + 1)) fun x => P x.1 ∗ ovr μ x.2
    have := finite_sum (antidiagonal (n + 1)) fun x => P' x.1 ∗ exitLaw μ x.2
    refine Measure.ext_of_charFun (funext fun t => ?_)
    simp only [cf_add, cf_sum, charFun_conv]
    refine algebra_renew (fun n => charFun (P n) t) (fun n => charFun (exitLaw μ n) t)
      (fun n => charFun (P' n) t) (fun n => charFun (ovr μ n) t) (charFun μ t) ?_ ?_ ?_ ?_ ?_ ?_ (n + 1)
    · simp [P, killed]
    · simp [exitLaw]
    · simp [P', P, killed]
    · simp [ovr, exitLaw]
    · exact fun k => step k t
    · intro k
      simp only [P', ovr, cf_neg]
      rw [step, hcf]
  have nP (k : ℕ) : ∀ᵐ x ∂(P k), 0 ≤ x := killed_nonneg μ k
  have nP' (k : ℕ) : ∀ᵐ x ∂(P' k), x ≤ 0 := by
    simp only [P']
    rw [ae_map_iff (by fun_prop) measurableSet_Iic]
    exact (nP k).mono fun x hx => by simpa using hx
  have nPs : ∀ᵐ x ∂(P' (n + 1)), x < 0 := by
    simp only [P']
    rw [ae_map_iff (by fun_prop) measurableSet_Iio]
    have : ∀ᵐ x ∂(P (n + 1)), x ≠ 0 := by
      rw [ae_iff]; simpa using h0 n
    filter_upwards [nP (n + 1), this] with x h1 h2
    have := lt_of_le_of_ne h1 (Ne.symm h2)
    simpa using this
  have hr := congrArg (Measure.restrictₗ (Ici (0 : ℝ))) hm
  simp only [map_add, map_sum, Measure.restrictₗ_apply] at hr
  rw [restrict_nonneg (nP (n + 1)), restrict_neg nPs,
    sum_congr rfl fun x _ => restrict_nonneg (ae_conv (r := fun x => 0 ≤ x) measurableSet_Ici
      (nP x.1) (over_pos μ x.2) fun _ _ h h' => add_nonneg h (le_of_lt h')),
    sum_congr rfl fun x _ => restrict_neg (ae_conv (r := fun x => x < 0) measurableSet_Iio
      (nP' x.1) (exit_neg μ x.2) fun _ _ h h' => add_neg_of_nonpos_of_neg h h')] at hr
  simpa [P] using hr.symm

/-! ### Laplace transforms -/

lemma lap_mem {a : ℝ} (ha : 0 ≤ a) {m : Measure ℝ} [IsFiniteMeasure m] (hm : m univ ≤ 1) (h : ∀ᵐ x ∂m, 0 ≤ x) :
    0 ≤ lap a m ∧ lap a m ≤ 1 := by
  refine ⟨integral_nonneg fun x => (Real.exp_pos _).le, ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := m) (C := 1) (f := fun x => Real.exp (-a * x))
    (h.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith)
  have h2 : m.real univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hm)
  unfold lap
  linarith [le_abs_self (∫ x, Real.exp (-a * x) ∂m), Real.norm_eq_abs (∫ x, Real.exp (-a * x) ∂m)]

lemma mass_step (n : ℕ) : killed μ (Ici 0) (n + 1) univ + exitLaw μ (n + 1) univ = killed μ (Ici 0) n univ := by
  simp only [killed, exitLaw]
  rw [← Measure.add_apply, Measure.restrict_add_restrict_compl measurableSet_Ici, Measure.conv,
    Measure.map_apply (by fun_prop) .univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod]
  simp

lemma killed_mass (n : ℕ) : killed μ (Ici 0) n univ ≤ 1 := by
  induction n with
  | zero => simp [killed]
  | succ n ih => exact (le_self_add.trans_eq (mass_step n)).trans ih

lemma over_mass (n : ℕ) : ovr μ n univ ≤ 1 := by
  unfold ovr
  rw [Measure.map_apply (by fun_prop) .univ, preimage_univ]
  cases n with
  | zero => simp [exitLaw]
  | succ n => exact (le_add_self.trans_eq (mass_step n)).trans (killed_mass n)

lemma abs_lapP {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : |lap a (killed μ (Ici 0) n)| ≤ 1 := by
  have := lap_mem ha (killed_mass (μ := μ) n) (killed_nonneg μ n)
  rw [abs_of_nonneg this.1]; exact this.2

lemma abs_lapN {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : |lap a (ovr μ n)| ≤ 1 := by
  have := lap_mem ha (over_mass (μ := μ) n) ((over_pos μ n).mono fun _ h => le_of_lt h)
  rw [abs_of_nonneg this.1]; exact this.2

/-- The transform of `S_{k+1}` on `S_{k+1} ≥ 0`. -/
def half (μ : Measure ℝ) (a : ℝ) (k : ℕ) : ℝ := ∫ x in Ici 0, Real.exp (-a * x) ∂killed μ univ (k + 1)

instance (n : ℕ) : IsProbabilityMeasure (killed μ univ n) := by
  induction n with
  | zero => unfold killed; infer_instance
  | succ n ih => unfold killed; rw [Measure.restrict_univ]; infer_instance

lemma abs_half {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : |half μ a k| ≤ 1 := by
  have := lap_mem ha (m := (killed μ univ (k + 1)).restrict (Ici 0))
    (by rw [Measure.restrict_apply_univ]; exact prob_le_one) (ae_restrict_mem measurableSet_Ici)
  change |lap a _| ≤ 1
  rw [abs_of_nonneg this.1]; exact this.2

theorem lap_rec {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ((n : ℝ) + 1) * lap a (killed μ (Ici 0) (n + 1)) =
      ∑ x ∈ antidiagonal n, half μ a x.1 * lap a (killed μ (Ici 0) x.2) := by
  have h := congrArg (fun m : Measure ℝ => ∫ x, Real.exp (-a * x) ∂m) (P185.recurrence μ (n + 1))
  rw [expInt_sum _ _ fun _ _ => expInt_bdd ha (killed_nonneg μ _),
    expInt_sum _ _ fun x _ => expInt_bdd ha (ae_conv (r := fun x => 0 ≤ x) measurableSet_Ici
        (pow_nonneg' μ x.1) (killed_nonneg μ x.2) fun _ _ h h' => add_nonneg h h')] at h
  simp only [expInt_conv, sum_const, card_range, nsmul_eq_mul] at h
  rw [Finset.Nat.sum_antidiagonal_succ] at h
  simp only [powOn, integral_zero_measure, zero_mul, zero_add] at h
  push_cast at h
  exact h

/-- **Spitzer's formula.** -/
theorem spitzer {a : ℝ} (ha : 0 ≤ a) {z : ℝ} (hz : |z| < 1) :
    ∑' n, lap a (killed μ (Ici 0) n) * z ^ n = Real.exp (∑' k : ℕ, z ^ (k + 1) / (k + 1) * half μ a k) :=
  exp_of_recurrence (fun k => half μ a k) (fun n => lap a (killed μ (Ici 0) n)) (abs_half ha) (abs_lapP ha)
    (by simp [lap, killed]) (lap_rec ha) hz

/-- **Renewal for the transforms.** -/
theorem renewal_lap (hs : μ.map (fun x => -x) = μ) (h0 : ∀ n, killed μ (Ici 0) (n + 1) {0} = 0) {a : ℝ} (ha : 0 ≤ a)
    {z : ℝ} (hz : |z| < 1) :
    ∑' n, lap a (killed μ (Ici 0) n) * z ^ n =
      1 + (∑' n, lap a (killed μ (Ici 0) n) * z ^ n) * ∑' n, lap a (ovr μ n) * z ^ n := by
  have hP := summable_bdd _ (abs_lapP (μ := μ) ha) hz
  have hN := summable_bdd _ (abs_lapN (μ := μ) ha) hz
  have hT := summable_norm_sum_mul_antidiagonal_of_summable_norm hP hN
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP hN]
  rw [hP.of_norm.tsum_eq_zero_add, hT.of_norm.tsum_eq_zero_add]
  have e0 : lap a (killed μ (Ici 0) 0) = 1 := by simp [lap, killed]
  have n0 : lap a (ovr μ 0) = 0 := by simp [lap, ovr, exitLaw]
  simp only [Finset.Nat.antidiagonal_zero, sum_singleton, e0, n0, pow_zero, mul_one, mul_zero, zero_add]
  congr 1
  refine tsum_congr fun n => ?_
  have h := congrArg (fun m : Measure ℝ => ∫ x, Real.exp (-a * x) ∂m) (renewal hs h0 n)
  rw [expInt_sum _ _ fun x _ => expInt_bdd ha (ae_conv (r := fun x => 0 ≤ x) measurableSet_Ici
        (killed_nonneg μ x.1) (over_pos μ x.2) fun _ _ h h' => add_nonneg h (le_of_lt h'))] at h
  simp only [expInt_conv] at h
  change lap a _ = ∑ x ∈ _, lap a _ * lap a _ at h
  rw [h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← HasAntidiagonal.mem_antidiagonal.1 hx, pow_add]; ring

end CriticalFK.P454
