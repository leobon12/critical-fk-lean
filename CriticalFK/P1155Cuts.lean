import CriticalFK.P201GreenC
import CriticalFK.P201Cut
import IGBlueprint.Lib.N25_1FinPolar
import IGBlueprint.Lib.N39_3FinCut

/-! P1155: energy estimates for products, truncations and translates, and
cutoffs of small energy near finitely many points. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace CriticalFK.P1155

/-- The Dirichlet integral over the plane. -/
def En (f : ℂ → ℝ) : ℝ := ∫ z, ‖fderiv ℝ f z‖ ^ 2

theorem en_nonneg (f : ℂ → ℝ) : 0 ≤ En f := integral_nonneg fun _ => sq_nonneg _

theorem int_en {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := IGBlueprint.Lib.N25_1Fin.integrable_energy hf hc

theorem int_sq {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable fun z => f z ^ 2 := IGBlueprint.Lib.N39_3Fin.sq_int hf hc

theorem fderiv_mul_sq {a b : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (z : ℂ) :
    ‖fderiv ℝ (fun w => a w * b w) z‖ ^ 2 ≤
      2 * (a z ^ 2 * ‖fderiv ℝ b z‖ ^ 2) + 2 * (b z ^ 2 * ‖fderiv ℝ a z‖ ^ 2) := by
  have h : fderiv ℝ (fun w => a w * b w) z = a z • fderiv ℝ b z + b z • fderiv ℝ a z :=
    fderiv_fun_mul (ha.differentiable (by simp) z) (hb.differentiable (by simp) z)
  rw [h]
  have h1 := norm_add_le (a z • fderiv ℝ b z) (b z • fderiv ℝ a z)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := sq_abs (a z)
  have h4 := sq_abs (b z)
  nlinarith [sq_nonneg (|a z| * ‖fderiv ℝ b z‖ - |b z| * ‖fderiv ℝ a z‖)]

theorem int_mul_en {a b : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) : Integrable fun z => a z ^ 2 * ‖fderiv ℝ b z‖ ^ 2 := by
  have h2 := hb.continuous_fderiv (by simp)
  have h1 := ha.continuous
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (hac.mono fun z hz h => hz ?_)
  simp [h]

theorem int_mul_en' {a b : ℂ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    Integrable fun z => a z ^ 2 * ‖fderiv ℝ b z‖ ^ 2 := by
  have h2 := hb.continuous_fderiv (by simp)
  have h1 := ha.continuous
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
    ((hbc.fderiv ℝ).mono fun z hz h => hz ?_)
  simp [h]

/-- The energy of a product with a compactly supported factor. -/
theorem en_mul {a b : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) : En (fun z => a z * b z) ≤
      2 * (∫ z, a z ^ 2 * ‖fderiv ℝ b z‖ ^ 2) + 2 * ∫ z, b z ^ 2 * ‖fderiv ℝ a z‖ ^ 2 := by
  have i1 := (int_mul_en' ha hb hbc).const_mul 2
  have i2 := (int_mul_en hb hbc ha).const_mul 2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  exact integral_mono (int_en (ha.mul hb) hbc.mul_left) (i1.add i2) (fderiv_mul_sq ha hb)

/-- Smooth truncations with uniformly bounded slope. -/
theorem exists_trunc : ∃ L : ℝ, 0 < L ∧ ∀ K : ℝ, 0 < K → ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ η 0 = 0 ∧
    (∀ t, |η t| ≤ |t|) ∧ (∀ t, |η t| ≤ 2 * K) ∧ (∀ t, |deriv η t| ≤ L) ∧
      ∀ t, |t - η t| ≤ t ^ 2 / K := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  let ξ : ℝ → ℝ := fun t => t * χ t
  have hξ : ContDiff ℝ ∞ ξ := contDiff_id.mul hχ
  have hξc : HasCompactSupport ξ := χ.hasCompactSupport.mul_left
  obtain ⟨L, hL⟩ := (hξc.deriv).exists_bound_of_continuous (hξ.continuous_deriv (by simp))
  refine ⟨|L| + 1, by positivity, fun K hK => ⟨fun t => K * ξ (t / K), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact contDiff_const.mul (hξ.comp (contDiff_id.div_const K))
  · simp [ξ]
  · intro t
    have e : K * ξ (t / K) = t * χ (t / K) := by simp only [ξ]; field_simp
    simp only [e, abs_mul, abs_of_nonneg (χ.nonneg (x := t / K))]
    exact mul_le_of_le_one_right (abs_nonneg _) χ.le_one
  · intro t
    have h : |ξ (t / K)| ≤ 2 := by
      by_cases h2 : 2 ≤ |t / K|
      · have : χ (t / K) = 0 := χ.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero]; exact h2)
        simp [ξ, this]
      · simp only [ξ, abs_mul, abs_of_nonneg (χ.nonneg (x := t / K))]
        exact (mul_le_of_le_one_right (abs_nonneg _) χ.le_one).trans (not_le.1 h2).le
    simp only [abs_mul, abs_of_pos hK]; nlinarith
  · intro t
    have h1 : HasDerivAt ξ (deriv ξ (t / K)) (t / K) :=
      (hξ.differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt (fun t => K * ξ (t / K)) (K * (deriv ξ (t / K) * (1 / K))) t :=
      (HasDerivAt.comp (h₂ := ξ) (h := fun t => t / K) t h1 ((hasDerivAt_id' t).div_const K)).const_mul K
    rw [h2.deriv, show K * (deriv ξ (t / K) * (1 / K)) = deriv ξ (t / K) by field_simp]
    have := hL (t / K)
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self L]
  · intro t
    have e : t - K * ξ (t / K) = t * (1 - χ (t / K)) := by simp only [ξ]; field_simp
    simp only [e]
    by_cases h : |t| ≤ K
    · have : χ (t / K) = 1 := χ.one_of_mem_closedBall (by
        rw [mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hK]
        exact (div_le_one hK).2 h)
      rw [this]; simp; positivity
    · rw [abs_mul, abs_of_nonneg (a := 1 - χ (t / K)) (by linarith [χ.le_one (x := t / K)]),
        le_div_iff₀ hK, ← sq_abs t]
      have h1 : 1 - χ (t / K) ≤ 1 := by linarith [χ.nonneg (x := t / K)]
      have h0 : 0 ≤ 1 - χ (t / K) := by linarith [χ.le_one (x := t / K)]
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
      nlinarith [abs_nonneg t, not_le.1 h, mul_nonneg (abs_nonneg t) h0]

/-- The energy of a truncated function. -/
theorem en_comp {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (h0 : η 0 = 0) {L : ℝ} (hL : ∀ t, |deriv η t| ≤ L)
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    En (fun z => η (f z)) ≤ L ^ 2 * En f := by
  unfold En
  rw [← integral_const_mul]
  refine integral_mono (int_en (hη.comp hf) (hc.comp_left h0)) ((int_en hf hc).const_mul _) fun z => ?_
  have h1 : HasFDerivAt (fun z => η (f z)) (deriv η (f z) • fderiv ℝ f z) z :=
    (hη.differentiable (by simp) (f z)).hasDerivAt.comp_hasFDerivAt z
      (hf.differentiable (by simp) z).hasFDerivAt
  simp only [h1.fderiv, norm_smul, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hL _) 2) (sq_nonneg _)

/-- Finitely many points have cutoffs of small energy. -/
theorem exists_points (N : Finset ℂ) {c : ℝ} (hc : 0 < c) : ∃ w : ℂ → ℝ, ContDiff ℝ ∞ w ∧
    HasCompactSupport w ∧ (∀ z, 0 ≤ w z) ∧ (∀ z, w z ≤ 1) ∧ En w ≤ c ∧ ∫ z, w z ^ 2 ≤ c ∧
      ∃ ρ > 0, ∀ p ∈ N, ∀ z ∈ ball p ρ, w z = 1 := by
  classical
  induction N using Finset.induction_on generalizing c with
  | empty =>
    refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, by simp, by simp, ?_, ?_, 1, one_pos, by simp⟩
    · simp only [En, fderiv_fun_const]; simp [hc.le]
    · simp [hc.le]
  | insert p N _ ih =>
    obtain ⟨w, h1, h2, h3, h4, h5, h6, ρ, hρ, h7⟩ := ih (c := c / 4) (by positivity)
    have e1 := (IGBlueprint.Lib.N25_1Fin.tendsto_energy p).eventually_lt_const (show 0 < c / 4 by positivity)
    have e2 := (IGBlueprint.Lib.N25_1Fin.tendsto_sq_cutoff p).eventually_lt_const (show 0 < c / 4 by positivity)
    obtain ⟨r, hr1, hr2, hr0, hrl⟩ := (e1.and (e2.and IGBlueprint.Lib.N25_1Fin.small_radii)).exists
    set l := InteractingSLE.Sec6.logCutoff p r with hl
    have l1 : ContDiff ℝ ∞ l := IGBlueprint.Lib.N25_1Fin.contDiff_logCutoff hr0 hrl
    have l2 : HasCompactSupport l := IGBlueprint.Lib.N25_1Fin.compact_logCutoff hr0 hrl
    have l3 : ∀ z, 0 ≤ l z := InteractingSLE.Sec6.logCutoff_nonneg
    have l4 : ∀ z, l z ≤ 1 := InteractingSLE.Sec6.logCutoff_le_one
    have a1 : ContDiff ℝ ∞ fun z => 1 - l z := contDiff_const.sub l1
    have e : (fun z => w z + (1 - w z) * l z) = fun z => w z + (1 - w z) * l z := rfl
    refine ⟨fun z => w z + (1 - w z) * l z, h1.add ((contDiff_const.sub h1).mul l1),
      h2.add l2.mul_left, fun z => ?_, fun z => ?_, ?_, ?_, min ρ r, lt_min hρ hr0, ?_⟩
    · nlinarith [h3 z, h4 z, l3 z]
    · nlinarith [h3 z, h4 z, l3 z, l4 z]
    · have i1 := (int_en h1 h2).const_mul 2
      have i2 := (int_en l1 l2).const_mul 2
      have : En (fun z => w z + (1 - w z) * l z) ≤ 2 * En w + 2 * En l := by
        unfold En
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
        refine integral_mono (int_en (h1.add ((contDiff_const.sub h1).mul l1)) (h2.add l2.mul_left))
          (i1.add i2) fun z => ?_
        have d1 := (h1.differentiable (by simp) z).hasFDerivAt
        have d2 := (l1.differentiable (by simp) z).hasFDerivAt
        have d3 := (d1.add ((d1.const_sub 1).mul d2)).fderiv
        have d4 : fderiv ℝ (fun z => w z + (1 - w z) * l z) z =
            (1 - l z) • fderiv ℝ w z + (1 - w z) • fderiv ℝ l z := by
          refine Eq.trans d3 ?_
          ext v; simp; ring
        show ‖fderiv ℝ (fun z => w z + (1 - w z) * l z) z‖ ^ 2 ≤ _
        rw [d4]
        have n1 : ‖(1 - l z) • fderiv ℝ w z‖ ≤ ‖fderiv ℝ w z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [l4 z])]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [l3 z])
        have n2 : ‖(1 - w z) • fderiv ℝ l z‖ ≤ ‖fderiv ℝ l z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [h4 z])]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [h3 z])
        have n3 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add n1 n2)) 2
        show _ ≤ 2 * ‖fderiv ℝ w z‖ ^ 2 + 2 * ‖fderiv ℝ l z‖ ^ 2
        nlinarith [sq_nonneg (‖fderiv ℝ w z‖ - ‖fderiv ℝ l z‖)]
      have h8 : En l < c / 4 := hr1
      linarith
    · have i1 := (int_sq h1.continuous h2).const_mul 2
      have i2 := (int_sq l1.continuous l2).const_mul 2
      have : ∫ z, (w z + (1 - w z) * l z) ^ 2 ≤ 2 * (∫ z, w z ^ 2) + 2 * ∫ z, l z ^ 2 := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
        refine integral_mono (int_sq (h1.add ((contDiff_const.sub h1).mul l1)).continuous
          (h2.add l2.mul_left)) (i1.add i2) fun z => ?_
        have n1 : (1 - w z) * l z ≤ l z := mul_le_of_le_one_left (l3 z) (by linarith [h3 z])
        have n0 : 0 ≤ (1 - w z) * l z := mul_nonneg (by linarith [h4 z]) (l3 z)
        show (w z + (1 - w z) * l z) ^ 2 ≤ 2 * w z ^ 2 + 2 * l z ^ 2
        have n2 := pow_le_pow_left₀ (add_nonneg (h3 z) n0) (add_le_add_right n1 (w z)) 2
        nlinarith [sq_nonneg (w z - l z)]
      linarith
    · intro q hq z hz
      rcases Finset.mem_insert.1 hq with rfl | hq
      · have : l z = 1 := InteractingSLE.Sec6.logCutoff_eq_one hr0 hrl (by
          rw [mem_ball, dist_eq_norm] at hz; exact (hz.trans_le (min_le_right _ _)).le)
        simp only [this]; ring
      · have := h7 q hq z (ball_subset_ball (min_le_left _ _) hz)
        simp only [this]; ring

/-- Translates in mean square. -/
theorem sq_shift {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : ℂ) :
    ∫ z, (f (z - v) - f z) ^ 2 ≤ ‖v‖ ^ 2 * En f := by
  have := IGBlueprint.Lib.N25_2.integral_sq_translate_le (hf.of_le (by simp)) hc (-v) 0
  simpa [sub_eq_add_neg, En] using this

end CriticalFK.P1155
