import CriticalFK.P1299Shift

/-! Weak limits with Gaussian fibres from one-sided shift inequalities. No limit law of the
pairs (x,z) is assumed to exist, and no normalizing constant occurs. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace CriticalFK.P1299

variable {ι : Type} [Fintype ι] {X : Type} [TopologicalSpace X] [MeasurableSpace X]

/-- Variances away from 0 and ∞, bounded fibre coordinate. -/
def tube (s : X → ι → ℝ) (K : ℝ) : Set (X × (ι → ℝ)) :=
  {p | ∀ i, K⁻¹ ≤ s p.1 i ∧ s p.1 i ≤ K ∧ |p.2 i| ≤ K}

omit [Fintype ι] [TopologicalSpace X] [MeasurableSpace X] in
theorem tube_mono (s : X → ι → ℝ) {K L : ℝ} (hK : 0 < K) (h : K ≤ L) : tube s K ⊆ tube s L :=
  fun _ hp i => ⟨(inv_anti₀ hK h).trans (hp i).1, (hp i).2.1.trans h, (hp i).2.2.trans h⟩

/-- Shifting costs at least the Gaussian factor, for nonnegative tests in a tube. -/
def ShiftBound (s : X → ι → ℝ) (m : ℕ → Measure (X × (ι → ℝ))) : Prop :=
  ∀ K > 0, ∀ (h : ι → ℝ) (q : X × (ι → ℝ) → ℝ), Continuous q → (∀ p, 0 ≤ q p) →
    (∀ p ∉ tube s K, q p = 0) → (∃ C, ∀ p, q p ≤ C) → ∀ ε > 0, ∀ᶠ j in atTop,
      ∫ p, q (p.1, p.2 + h) * ratio (s p.1) h p.2 ∂m j ≤ ∫ p, q p ∂m j + ε

variable [BorelSpace X] {s : X → ι → ℝ} {m : ℕ → Measure (X × (ι → ℝ))}

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem shifted_bound {K C : ℝ} (hK : 0 < K) (h : ι → ℝ) {q : X × (ι → ℝ) → ℝ}
    (h0 : ∀ p, 0 ≤ q p) (hq : ∀ p ∉ tube s K, q p = 0) (hC : ∀ p, q p ≤ C)
    (p : X × (ι → ℝ)) :
    q (p.1, p.2 + h) * ratio (s p.1) h p.2 ≤
      C * Real.exp (∑ i, (K + ‖h‖) * (K + ‖h‖) * |h i|) := by
  have hC0 : 0 ≤ C := (h0 p).trans (hC p)
  by_cases hp : (p.1, p.2 + h) ∈ tube s K
  · refine mul_le_mul (hC _) (ratio_le (by positivity) (fun i => ?_) fun i => ?_)
      (ratio_pos _ _ _).le hC0
    · exact (inv_anti₀ hK (by linarith [norm_nonneg h])).trans (hp i).1
    · have h1 := (hp i).2.2
      have h2 := norm_le_pi_norm h i
      rw [Real.norm_eq_abs] at h2
      calc |p.2 i| = |(p.2 + h) i - h i| := by simp
        _ ≤ |(p.2 + h) i| + |h i| := abs_sub _ _
        _ ≤ _ := add_le_add h1 h2
  · rw [hq _ hp, zero_mul]; positivity

omit [BorelSpace X] in
/-- The inequality for h and for -h gives equality in the limit. -/
theorem shift_limit (hs : Continuous s) [∀ j, IsFiniteMeasure (m j)] (hQ : ShiftBound s m)
    {K : ℝ} (hK : 0 < K) (h : ι → ℝ) {q : X × (ι → ℝ) → ℝ} (hc : Continuous q)
    (h0 : ∀ p, 0 ≤ q p) (hq : ∀ p ∉ tube s K, q p = 0) {C : ℝ} (hC : ∀ p, q p ≤ C) :
    Tendsto (fun j => ∫ p, q (p.1, p.2 + h) * ratio (s p.1) h p.2 ∂m j - ∫ p, q p ∂m j)
      atTop (𝓝 0) := by
  let t : X → ι → ℝ := fun x i => max (s x i) K⁻¹
  have ht : Continuous t := continuous_pi fun i =>
    ((continuous_apply i).comp hs).max continuous_const
  have htp : ∀ x i, 0 < t x i := fun x i => (inv_pos.2 hK).trans_le (le_max_right _ _)
  let r : X × (ι → ℝ) → ℝ := fun p => q (p.1, p.2 + h) * ratio (s p.1) h p.2
  have hr : ∀ p, r p = q (p.1, p.2 + h) * ratio (t p.1) h p.2 := by
    intro p
    by_cases hp : (p.1, p.2 + h) ∈ tube s K
    · have : t p.1 = s p.1 := funext fun i => max_eq_left (hp i).1
      simp only [r, this]
    · simp only [r, hq _ hp, zero_mul]
  have hrc : Continuous r := by
    have : r = fun p => q (p.1, p.2 + h) * ratio (t p.1) h p.2 := funext hr
    rw [this]
    refine (hc.comp (by fun_prop)).mul ?_
    unfold ratio
    refine Real.continuous_exp.comp (Continuous.neg (continuous_finsetSum _ fun i _ => ?_))
    refine Continuous.div (by fun_prop) ?_ fun p => ?_
    · exact continuous_const.mul ((continuous_apply i).comp (ht.comp continuous_fst))
    · have := htp p.1 i; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := hQ K hK h q hc h0 hq ⟨C, hC⟩ (ε / 2) (half_pos hε)
  have h2 := hQ (K + ‖h‖) (by positivity) (-h) r hrc
    (fun p => mul_nonneg (h0 _) (ratio_pos _ _ _).le) (fun p hp => by
      have : (p.1, p.2 + h) ∉ tube s K := fun hin => hp fun i =>
        ⟨(inv_anti₀ hK (by linarith [norm_nonneg h])).trans (hin i).1,
          (hin i).2.1.trans (by linarith [norm_nonneg h]), by
          have h1 := (hin i).2.2
          have h2 := norm_le_pi_norm h i
          rw [Real.norm_eq_abs] at h2
          calc |p.2 i| = |(p.2 + h) i - h i| := by simp
            _ ≤ |(p.2 + h) i| + |h i| := abs_sub _ _
            _ ≤ _ := add_le_add h1 h2⟩
      simp only [r, hq _ this, zero_mul]) ⟨_, shifted_bound hK h h0 hq hC⟩ (ε / 2) (half_pos hε)
  have e : ∀ p : X × (ι → ℝ), r (p.1, p.2 + -h) * ratio (s p.1) (-h) p.2 = q p := by
    intro p
    simp only [r, ← sub_eq_add_neg, sub_add_cancel, mul_assoc, ratio_neg_cancel, mul_one]
  simp only [e] at h2
  filter_upwards [h1, h2] with j h1 h2
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

/-- Density of N(0,2s) with respect to N(0,1), one factor for each coordinate. The sum of n
geometric runs has variance 2 n, the reference discrepancy has variance P. -/
def gaussRatio (s z : ι → ℝ) : ℝ :=
  ∏ i, Real.exp (z i ^ 2 / 2 - z i ^ 2 / (4 * s i)) / Real.sqrt (2 * s i)

/-- The factor of a shift by h for N(0,1). -/
def stdRatio (h z : ι → ℝ) : ℝ := Real.exp (-∑ i, (2 * z i * h i + h i ^ 2) / 2)

theorem gaussRatio_shift (s h z : ι → ℝ) :
    gaussRatio s (z + h) * stdRatio h z = gaussRatio s z * ratio s h z := by
  unfold gaussRatio stdRatio ratio
  simp only [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib, div_mul_eq_mul_div,
    ← Real.exp_add]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  simp only [Pi.add_apply]
  ring

theorem gaussRatio_nonneg (s z : ι → ℝ) : 0 ≤ gaussRatio s z :=
  Finset.prod_nonneg fun _ _ => div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

theorem stdRatio_ge {K : ℝ} {h z : ι → ℝ} (hz : ∀ i, |z i| ≤ K) :
    Real.exp (-∑ i, (2 * K * |h i| + h i ^ 2) / 2) ≤ stdRatio h z := by
  refine Real.exp_le_exp.2 (neg_le_neg (Finset.sum_le_sum fun i _ => ?_))
  have h1 : z i * h i ≤ K * |h i| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hz i) (abs_nonneg _))
  linarith

theorem stdRatio_le {K : ℝ} {h z : ι → ℝ} (hz : ∀ i, |z i| ≤ K) :
    stdRatio h z ≤ Real.exp (∑ i, K * |h i|) := by
  unfold stdRatio
  rw [← Finset.sum_neg_distrib]
  refine Real.exp_le_exp.2 (Finset.sum_le_sum fun i _ => ?_)
  have h1 : -(z i * h i) ≤ K * |h i| := (neg_le_abs _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hz i) (abs_nonneg _))
  nlinarith [sq_nonneg (h i)]

theorem shifted_abs {K : ℝ} {h z : ι → ℝ} (i : ι) (hz : |(z + h) i| ≤ K) :
    |z i| ≤ K + ‖h‖ := by
  have h2 := norm_le_pi_norm h i
  rw [Real.norm_eq_abs] at h2
  calc |z i| = |(z + h) i - h i| := by simp
    _ ≤ |(z + h) i| + |h i| := abs_sub _ _
    _ ≤ _ := add_le_add hz h2

end CriticalFK.P1299
