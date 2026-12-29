import CriticalFK.P34MaxConv
import CriticalFK.P185WeakSpitzerReal

/-! The Laplace transform of the running maximum: `max_laplace`, and `maxLaw` as
the law of the maximum of the partial sums under the product measure. -/

noncomputable section
open Set MeasureTheory Finset
open scoped ENNReal MeasureTheory
namespace CriticalFK.P34
open P185

/-- Maximum of the partial sums (including the empty one). -/
def runMax : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, w => max 0 (w 0 + runMax n fun i => w i.succ)

lemma measurable_runMax (n : ℕ) : Measurable (runMax n) := by
  induction n with
  | zero => exact (measurable_const : Measurable fun _ : Fin 0 → ℝ => (0 : ℝ))
  | succ n ih =>
    change Measurable fun w : Fin (n + 1) → ℝ => max 0 (w 0 + runMax n fun i => w i.succ)
    exact measurable_const.max ((measurable_pi_apply 0).add
      (ih.comp (Measurable.of_eval fun i => measurable_pi_apply i.succ)))

lemma runMax_nonneg (n : ℕ) (w : Fin n → ℝ) : 0 ≤ runMax n w := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

lemma runMax_le_iff (n : ℕ) (S : ℕ → ℝ) (b : ℝ) :
    runMax n (fun i : Fin n => S (i + 1) - S i) ≤ b ↔ ∀ k ≤ n, S k - S 0 ≤ b := by
  induction n generalizing S b with
  | zero => simp [runMax]
  | succ n ih =>
    have h := ih (fun k => S (k + 1)) (b - (S 1 - S 0))
    simp only [zero_add] at h
    simp only [runMax, max_le_iff, Fin.val_zero, Fin.val_succ, zero_add]
    rw [← le_sub_iff_add_le', h]
    constructor
    · rintro ⟨h0, h1⟩ k hk
      cases k with
      | zero => simpa using h0
      | succ k => linarith [h1 k (by omega)]
    · intro h1
      exact ⟨by simpa using h1 0 (by omega), fun k hk => by linarith [h1 (k + 1) (by omega)]⟩

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem maxLaw_eq_map (n : ℕ) :
    maxLaw μ n = (Measure.pi fun _ : Fin n => μ).map (runMax n) := by
  induction n with
  | zero =>
    have : runMax 0 = fun _ => 0 := rfl
    rw [this, Measure.map_const]; simp [maxLaw]
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).map_eq
    have hadd : Measurable fun x : ℝ × ℝ => x.1 + x.2 := by fun_prop
    have h1 : μ.prod (maxLaw μ n) =
        (μ.prod (Measure.pi fun _ : Fin n => μ)).map (Prod.map id (runMax n)) := by
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_runMax n), Measure.map_id, ih]
    rw [maxLaw, Measure.conv, h1, Measure.map_map hadd (measurable_id.prodMap (measurable_runMax n)),
      Measure.map_map meas_max (hadd.comp (measurable_id.prodMap (measurable_runMax n))),
      show (μ.prod (Measure.pi fun _ : Fin n => μ)) = _ from hmp.symm,
      Measure.map_map (meas_max.comp (hadd.comp (measurable_id.prodMap (measurable_runMax n))))
        (MeasurableEquiv.measurable _)]
    congr 1

/-! ### Laplace transforms -/

lemma expInt_bdd {a : ℝ} (ha : 0 ≤ a) {m : Measure ℝ} [IsFiniteMeasure m]
    (h : ∀ᵐ x ∂m, 0 ≤ x) : Integrable (fun x => Real.exp (-a * x)) m := by
  refine Integrable.of_bound (C := 1) (by fun_prop) (h.mono fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith

lemma expInt_conv (a : ℝ) (m m' : Measure ℝ) [IsFiniteMeasure m] [IsFiniteMeasure m'] :
    ∫ x, Real.exp (-a * x) ∂(m ∗ m') =
      (∫ x, Real.exp (-a * x) ∂m) * ∫ x, Real.exp (-a * x) ∂m' := by
  rw [Measure.conv, integral_map (by fun_prop) (by fun_prop), ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [← Real.exp_add]; congr 1; ring

lemma expInt_sum {ι : Type*} (s : Finset ι) (m : ι → Measure ℝ) {f : ℝ → ℝ}
    (h : ∀ i ∈ s, Integrable f (m i)) :
    ∫ x, f x ∂(∑ i ∈ s, m i) = ∑ i ∈ s, ∫ x, f x ∂(m i) :=
  integral_finset_sum_measure h

/-- The transform of `S_k^+`. -/
def posLap (a : ℝ) (k : ℕ) : ℝ := ∫ x, Real.exp (-a * max 0 x) ∂killed μ univ k

def maxLap (a : ℝ) (n : ℕ) : ℝ := ∫ x, Real.exp (-a * x) ∂maxLaw μ n

lemma lap_mem {a : ℝ} (ha : 0 ≤ a) {m : Measure ℝ} [IsProbabilityMeasure m] {f : ℝ → ℝ}
    (h : ∀ᵐ x ∂m, 0 ≤ f x) :
    0 ≤ ∫ x, Real.exp (-a * f x) ∂m ∧ ∫ x, Real.exp (-a * f x) ∂m ≤ 1 := by
  refine ⟨integral_nonneg fun x => (Real.exp_pos _).le, ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := m) (C := 1) (f := fun x => Real.exp (-a * f x))
    (h.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith)
  simpa using (le_abs_self _).trans this

lemma posLap_mem {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ posLap μ a k ∧ posLap μ a k ≤ 1 :=
  lap_mem ha (ae_of_all _ fun x => le_max_left _ _)

lemma maxLap_mem {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ maxLap μ a n ∧ maxLap μ a n ≤ 1 :=
  lap_mem (f := fun x => x) ha (maxLaw_nonneg μ n)

/-- The recurrence for the transforms. -/
theorem lap_recurrence {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ((n : ℝ) + 1) * maxLap μ a (n + 1) =
      ∑ x ∈ antidiagonal n, posLap μ a (x.1 + 1) * maxLap μ a x.2 := by
  have h := congrArg (fun m : Measure ℝ => ∫ x, Real.exp (-a * x) ∂m) (max_recurrence μ (n + 1))
  rw [expInt_sum _ _ fun _ _ => expInt_bdd ha (maxLaw_nonneg μ _),
    expInt_sum _ _ fun x _ => expInt_bdd ha (ae_conv (r := fun x => 0 ≤ x) measurableSet_Ici
        (posPow_nonneg μ x.1) (maxLaw_nonneg μ x.2) fun _ _ h h' => add_nonneg h h')] at h
  simp only [expInt_conv, sum_const, card_range, nsmul_eq_mul] at h
  rw [Finset.Nat.sum_antidiagonal_succ] at h
  simp only [posPow, integral_zero_measure, zero_mul, zero_add] at h
  have e (k : ℕ) : ∫ x, Real.exp (-a * x) ∂(killed μ univ (k + 1)).map (max 0) =
      posLap μ a (k + 1) :=
    integral_map meas_max.aemeasurable (by fun_prop)
  simp only [e] at h
  push_cast at h
  exact h

/-- **Spitzer's identity for the maximum**, `0 ≤ z < 1`, `a ≥ 0`. -/
theorem max_laplace {a : ℝ} (ha : 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    ∑' n, maxLap μ a n * z ^ n =
      Real.exp (∑' k : ℕ, z ^ (k + 1) / (k + 1) * posLap μ a (k + 1)) := by
  refine exp_of_recurrence (fun k => posLap μ a (k + 1)) (maxLap μ a) (fun n => ?_) (fun n => ?_)
    (by simp [maxLap, maxLaw]) (lap_recurrence μ ha) (by rwa [abs_of_nonneg hz])
  · rw [abs_of_nonneg (posLap_mem μ ha _).1]; exact (posLap_mem μ ha _).2
  · rw [abs_of_nonneg (maxLap_mem μ ha _).1]; exact (maxLap_mem μ ha _).2

/-- Normalized form: the horizon is geometric with parameter `z`. -/
theorem max_laplace_geometric {a : ℝ} (ha : 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    (1 - z) * ∑' n, maxLap μ a n * z ^ n =
      Real.exp (-∑' k : ℕ, z ^ (k + 1) / (k + 1) * (1 - posLap μ a (k + 1))) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := z) (by rwa [abs_of_nonneg hz])
  have hp : Summable fun k : ℕ => z ^ (k + 1) / ((k : ℝ) + 1) * posLap μ a (k + 1) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (posLap_mem μ ha _).1)
      (fun k => mul_le_of_le_one_right (by positivity) (posLap_mem μ ha _).2) hs.summable
  have e : ∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) * (1 - posLap μ a (k + 1)) =
      -Real.log (1 - z) - ∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) * posLap μ a (k + 1) := by
    rw [← hs.tsum_eq, ← hs.summable.tsum_sub hp]
    exact tsum_congr fun k => by ring
  rw [e, max_laplace μ ha hz hz1, neg_sub, sub_neg_eq_add, Real.exp_add,
    Real.exp_log (by linarith), mul_comm]

end CriticalFK.P34
