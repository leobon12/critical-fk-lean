import CriticalFK.P1319Plan
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! P1368: the one-dimensional ramps, `P1319.Gap2`.
Let `φ` be a smooth probability bump on `[1,2]` and `K'' = φ`, `K = 0` on `(-∞,1]`.
Then `K x = x - m` for `x ≥ 2`, with `m ≥ 1`. The ramp is
`(a K(x/a) - t K(x/t)) / (m (t-a))`; no moment has to be computed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
namespace CriticalFK.P1368

/-- A primitive of a smooth function is smooth. -/
theorem contDiff_of_hasDerivAt {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) f := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (h x).differentiableAt, ?_⟩
  rwa [show deriv f = g from funext fun x => (h x).deriv]

/-- The model ramp at scale one. -/
theorem exists_model : ∃ (φ F K : ℝ → ℝ) (m : ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ x, 0 ≤ φ x) ∧ Function.support φ ⊆ Icc 1 2 ∧
    (∫ x, φ x) = 1 ∧ (∀ x, HasDerivAt F (φ x) x) ∧ (∀ x, HasDerivAt K (F x) x) ∧
    (∀ x, x ≤ 1 → K x = 0) ∧ (∀ x, 2 ≤ x → K x = x - m) ∧ 1 ≤ m := by
  let f : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : ℝ → ℝ := f.normed volume
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := f.contDiff_normed
  have h0 : ∀ x, 0 ≤ φ x := f.nonneg_normed
  have hs : Function.support φ ⊆ Ioo 1 2 := by
    intro x hx
    have hx' : x ∈ Metric.ball (3 / 2 : ℝ) (1 / 2) := by
      have := f.support_normed_eq (μ := volume)
      exact this ▸ hx
    rw [Real.ball_eq_Ioo] at hx'
    constructor <;> linarith [hx'.1, hx'.2]
  have h1 : (∫ x, φ x) = 1 := f.integral_normed
  let F : ℝ → ℝ := fun x => ∫ y in (1 : ℝ)..x, φ y
  have hF : ∀ x, HasDerivAt F (φ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hφ.continuous.intervalIntegrable _ _)
      (hφ.continuous.stronglyMeasurableAtFilter _ _) hφ.continuous.continuousAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have hF0 : ∀ x, x ≤ 1 → F x = 0 := by
    intro x hx
    have : EqOn φ (fun _ => 0) (uIcc 1 x) := by
      intro y hy
      rw [uIcc_of_ge hx] at hy
      by_contra h
      exact absurd (hs h).1 (not_lt.2 hy.2)
    change (∫ y in (1 : ℝ)..x, φ y) = 0
    rw [intervalIntegral.integral_congr this]
    simp
  have hF1 : ∀ x, 2 ≤ x → F x = 1 := by
    intro x hx
    rw [← h1]
    exact intervalIntegral.integral_eq_integral_of_support_subset
      (fun y hy => ⟨(hs hy).1, (hs hy).2.le.trans hx⟩)
  have hmono : Monotone F := monotone_of_deriv_nonneg (fun x => (hF x).differentiableAt)
    (fun x => by rw [(hF x).deriv]; exact h0 x)
  have hFle : ∀ x, F x ≤ 1 := fun x =>
    (hmono (le_max_left x 2)).trans (hF1 _ (le_max_right x 2)).le
  let K : ℝ → ℝ := fun x => ∫ y in (1 : ℝ)..x, F y
  have hK : ∀ x, HasDerivAt K (F x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable _ _)
      (hFc.stronglyMeasurableAtFilter _ _) hFc.continuousAt
  refine ⟨φ, F, K, 2 - K 2, hφ, h0, hs.trans Ioo_subset_Icc_self, h1, hF, hK, ?_, ?_, ?_⟩
  · intro x hx
    have : EqOn F (fun _ => 0) (uIcc 1 x) := by
      intro y hy
      rw [uIcc_of_ge hx] at hy
      exact hF0 y hy.2
    change (∫ y in (1 : ℝ)..x, F y) = 0
    rw [intervalIntegral.integral_congr this]
    simp
  · intro x hx
    have h2 : (∫ y in (2 : ℝ)..x, F y) = x - 2 := by
      have : EqOn F (fun _ => 1) (uIcc 2 x) := by
        intro y hy
        rw [uIcc_of_le hx] at hy
        exact hF1 y hy.1
      rw [intervalIntegral.integral_congr this]
      simp
    have h3 : K 2 + (∫ y in (2 : ℝ)..x, F y) = K x :=
      intervalIntegral.integral_add_adjacent_intervals
        (hFc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _)
    linarith
  · have : K 2 ≤ ∫ _y in (1 : ℝ)..2, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) (hFc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun y _ => hFle y)
    norm_num at this
    linarith

/-- A rescaled bump has its closed support in `[a,2a]`. -/
theorem tsupport_scaled {φ : ℝ → ℝ} (hs : Function.support φ ⊆ Icc 1 2) {a : ℝ}
    (ha : 0 < a) (c : ℝ) : tsupport (fun x => c * φ (x / a)) ⊆ Icc a (2 * a) := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  have h := hs (show φ (x / a) ≠ 0 from fun h => hx (by simp [h]))
  exact ⟨by simpa using (le_div_iff₀ ha).1 h.1, (div_le_iff₀ ha).1 h.2⟩

theorem Gap2_of : CriticalFK.P1319.Gap2 := by
  intro d hd
  obtain ⟨φ, F, K, m, hφ, h0, hs, h1, hF, hK, hK0, hK1, hm⟩ := exists_model
  have hKs : ContDiff ℝ (⊤ : ℕ∞) K :=
    contDiff_of_hasDerivAt hK (contDiff_of_hasDerivAt hF hφ)
  let c : ℝ := min d 1
  have hc : 0 < c := lt_min hd one_pos
  have hcd : c ≤ d := min_le_left _ _
  let k : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hk : ∀ n, 1 ≤ k n := fun n => by simp [k]
  have hk0 : ∀ n, 0 < k n := fun n => one_pos.trans_le (hk n)
  let t : ℕ → ℝ := fun n => c / (8 * k n)
  let a : ℕ → ℝ := fun n => t n / (16 * k n ^ 2)
  have ht : ∀ n, 0 < t n := fun n => div_pos hc (by have := hk0 n; positivity)
  have ha : ∀ n, 0 < a n := fun n => div_pos (ht n) (by have := hk0 n; positivity)
  have hat : ∀ n, a n ≤ t n / 16 := fun n =>
    div_le_div_of_nonneg_left (ht n).le (by norm_num) (by nlinarith [hk n])
  have htc : ∀ n, t n ≤ c / 8 := fun n =>
    div_le_div_of_nonneg_left hc.le (by norm_num) (by linarith [hk n])
  let M : ℕ → ℝ := fun n => 1 / (m * (t n - a n))
  have hD : ∀ n, 0 < m * (t n - a n) := fun n =>
    mul_pos (by linarith) (by linarith [hat n, ht n])
  have hM : ∀ n, 0 < M n := fun n => one_div_pos.2 (hD n)
  have hinv : Tendsto (fun n => 1 / k n) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hscale : ∀ {f f' : ℝ → ℝ} (_ : ∀ x, HasDerivAt f (f' x) x) (s x : ℝ),
      HasDerivAt (fun y => f (y / s)) (f' (x / s) / s) x := by
    intro f f' h s x
    have := (h (x / s)).comp x ((hasDerivAt_id x).div_const s)
    simpa [Function.comp_def, div_eq_mul_inv] using this
  have hG1 : ∀ n x, HasDerivAt (fun y => M n * (a n * K (y / a n) - t n * K (y / t n)))
      (M n * (F (x / a n) - F (x / t n))) x := by
    intro n x
    have h := (((hscale hK (a n) x).const_mul (a n)).sub
      ((hscale hK (t n) x).const_mul (t n))).const_mul (M n)
    rwa [mul_div_cancel₀ _ (ha n).ne', mul_div_cancel₀ _ (ht n).ne'] at h
  refine ⟨{
    a := a
    t := t
    G := fun n x => M n * (a n * K (x / a n) - t n * K (x / t n))
    b₁ := fun n x => M n / a n * φ (x / a n)
    b₂ := fun n x => M n / t n * φ (x / t n)
    a_pos := ha
    separated := fun n => by linarith [hat n, ht n]
    small := fun n => by linarith [htc n]
    smooth_G := fun n => contDiff_const.mul
      ((contDiff_const.mul (hKs.comp (contDiff_id.div_const _))).sub
        (contDiff_const.mul (hKs.comp (contDiff_id.div_const _))))
    smooth_b₁ := fun n => contDiff_const.mul (hφ.comp (contDiff_id.div_const _))
    smooth_b₂ := fun n => contDiff_const.mul (hφ.comp (contDiff_id.div_const _))
    nonneg_b₁ := fun n x => mul_nonneg (div_pos (hM n) (ha n)).le (h0 _)
    nonneg_b₂ := fun n x => mul_nonneg (div_pos (hM n) (ht n)).le (h0 _)
    supp_b₁ := fun n => tsupport_scaled hs (ha n) _
    supp_b₂ := fun n => tsupport_scaled hs (ht n) _
    low := ?_
    high := ?_
    second := ?_
    mass_bound := ?_
    t_zero := ?_
    ratio_zero := ?_ }⟩
  · intro n x hx
    have e1 := hK0 (x / a n) ((div_le_one (ha n)).2 (by linarith [ha n]))
    have e2 := hK0 (x / t n) ((div_le_one (ht n)).2 (by linarith [ha n, hat n, ht n]))
    simp [e1, e2]
  · intro n x hx
    have e1 := hK1 (x / a n) ((le_div_iff₀ (ha n)).2 (by linarith [hat n, ht n]))
    have e2 := hK1 (x / t n) ((le_div_iff₀ (ht n)).2 hx)
    have e : a n * (x / a n - m) - t n * (x / t n - m) = m * (t n - a n) := by
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ (ha n).ne', mul_div_cancel₀ _ (ht n).ne']
      ring
    change M n * (a n * K (x / a n) - t n * K (x / t n)) = 1
    rw [e1, e2, e]
    exact one_div_mul_cancel (hD n).ne'
  · intro n x
    rw [show deriv (fun y => M n * (a n * K (y / a n) - t n * K (y / t n))) =
      fun y => M n * (F (y / a n) - F (y / t n)) from funext fun y => (hG1 n y).deriv]
    refine (((hscale hF (a n) x).sub (hscale hF (t n) x)).const_mul (M n)).deriv.trans ?_
    ring
  · intro n
    have e : (∫ x, M n / a n * φ (x / a n)) = M n := by
      rw [integral_const_mul, Measure.integral_comp_div φ (a n), h1, abs_of_pos (ha n)]
      simp [(ha n).ne']
    rw [e]
    change 1 / (m * (t n - a n)) ≤ 2 / t n
    rw [div_le_div_iff₀ (hD n) (ht n)]
    nlinarith [hat n, ht n, mul_nonneg (sub_nonneg.2 hm)
      (show 0 ≤ t n - a n by linarith [hat n, ht n])]
  · have := hinv.const_mul (c / 8)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    have := (hk0 n).ne'
    simp only [t]
    field_simp
  · have := hinv.const_mul (1 / (2 * c))
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    have := (hk0 n).ne'
    have := hc.ne'
    simp only [a, t]
    field_simp
    norm_num

#print axioms Gap2_of
end CriticalFK.P1368
