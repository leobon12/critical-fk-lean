import CriticalFK.P1223Defs
import InteractingSLE.Spec.Sobolev.Kernel
import IGBlueprint.Lib.N37_3Obs

/-! P1223: the smoothed quadrants are a continuous family of tests of the half-plane, and a
distribution passes through their integrals. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint TopologicalSpace Function
open InteractingSLE.Sobolev
open scoped ContDiff Distributions
namespace CriticalFK.P1223

variable {w m : ℝ} {N : ℕ}

theorem contDiff_ker (w : ℝ) (N : ℕ) (m : ℝ) : ContDiff ℝ ∞ (uncurry (ker w N m)) := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1) := contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.2) := contDiff_snd
  have hb : ContDiff ℝ ∞ (bmp N) := (bmp N).contDiff
  have hG : ContDiff ℝ ∞ (G m) := contDiff_G m
  have hst : ContDiff ℝ ∞ (st m) := (hG.comp hr).mul (hG.comp hi)
  have hk : ContDiff ℝ ∞ (kap w (N + 2) m) :=
    (hs.comp ((contDiff_const.mul hi).sub contDiff_const)).mul
      ((hs.comp (contDiff_const.sub (hi.div_const w))).mul
        ((hs.comp (contDiff_const.sub hr)).mul (hs.comp (contDiff_const.add hr))))
  exact (hb.comp h1).mul ((hk.comp h2).mul (hst.comp (h2.sub h1)))

theorem kap_zero (hw : 0 < w) (hm : 0 < m) {p : ℂ} (hp : p ∉ KK w N m) :
    kap w (N + 2) m p = 0 := by
  have hz {x : ℝ} (h : x ≤ 0) := Real.smoothTransition.zero_of_nonpos h
  have hp' : ¬ ((-((N : ℝ) + 2) ≤ p.re ∧ p.re ≤ N + 2) ∧ (1 / m ≤ p.im ∧ p.im ≤ (N + 2) * w)) := hp
  unfold kap
  by_cases h1 : -((N : ℝ) + 2) ≤ p.re
  · by_cases h2 : p.re ≤ N + 2
    · by_cases h3 : 1 / m ≤ p.im
      · have h4 : (N + 2) * w < p.im := by
          by_contra h; exact hp' ⟨⟨h1, h2⟩, h3, not_lt.1 h⟩
        have h5 := (lt_div_iff₀ hw).2 h4
        rw [hz (x := (N : ℝ) + 2 - p.im / w) (by linarith)]
        simp
      · have h4 := (lt_div_iff₀ hm).1 (not_le.1 h3)
        rw [hz (x := m * p.im - 1) (by linarith)]
        simp
    · rw [hz (x := (N : ℝ) + 2 - p.re) (by linarith)]
      simp
  · rw [hz (x := (N : ℝ) + 2 + p.re) (by linarith)]
    simp

theorem ker_zero (hw : 0 < w) (hm : 0 < m) (q p : ℂ) (hp : p ∉ KK w N m) :
    ker w N m q p = 0 := by
  rw [ker, kap_zero hw hm hp, zero_mul, mul_zero]

theorem mul_le1 {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans hb1

theorem ker_mem (w : ℝ) (N : ℕ) (m : ℝ) (q p : ℂ) : 0 ≤ ker w N m q p ∧ ker w N m q p ≤ 1 := by
  have n (x : ℝ) := Real.smoothTransition.nonneg x
  have o (x : ℝ) := Real.smoothTransition.le_one x
  have hk : 0 ≤ kap w (N + 2) m p ∧ kap w (N + 2) m p ≤ 1 := by
    unfold kap
    exact ⟨mul_nonneg (n _) (mul_nonneg (n _) (mul_nonneg (n _) (n _))),
      mul_le1 (o _) (mul_nonneg (n _) (mul_nonneg (n _) (n _)))
        (mul_le1 (o _) (mul_nonneg (n _) (n _)) (mul_le1 (o _) (n _) (o _)))⟩
  have hs : 0 ≤ st m (p - q) ∧ st m (p - q) ≤ 1 :=
    ⟨mul_nonneg (G_nonneg _ _) (G_nonneg _ _),
      mul_le1 (G_le_one _ _) (G_nonneg _ _) (G_le_one _ _)⟩
  exact ⟨mul_nonneg (bmp N).nonneg (mul_nonneg hk.1 hs.1),
    mul_le1 (bmp N).le_one (mul_nonneg hk.1 hs.1) (mul_le1 hk.2 hs.1 hs.2)⟩

theorem KK_sub (hm : 0 < m) : (KK w N m : Set ℂ) ⊆ hWin := by
  intro p hp
  have h : p.re ∈ Icc (-((N : ℝ) + 2)) (N + 2) ∧ p.im ∈ Icc (1 / m) (((N : ℝ) + 2) * w) := hp
  exact lt_of_lt_of_le (by positivity : 0 < 1 / m) h.2.1

theorem ker_bdd (hw : 0 < w) (hm : 0 < m) (i : ℕ) :
    ∃ C, ∀ ξ x, ‖iteratedFDeriv ℝ i (ker w N m ξ) x‖ ≤ C * (1 + ‖ξ‖) ^ i := by
  have hc : HasCompactSupport (uncurry (ker w N m)) := by
    refine HasCompactSupport.intro
      ((isCompact_closedBall (0 : ℂ) (bmp N).rOut).prod (KK w N m).isCompact) fun p hp => ?_
    rcases not_and_or.1 hp with h | h
    · have : bmp N p.1 = 0 := (bmp N).zero_of_le_dist (not_le.1 h).le
      simp [uncurry, ker, this]
    · exact ker_zero hw hm _ _ h
  obtain ⟨C, hC⟩ := ((contDiff_ker w N m).continuous_iteratedFDeriv
    (m := i) (by exact_mod_cast le_top)).bounded_above_of_compact_support (hc.iteratedFDeriv i)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, fun ξ x => ((norm_iteratedFDeriv_kernel_le (contDiff_ker w N m) i ξ x).trans
    (hC _)).trans ?_⟩
  exact le_mul_of_one_le_right hC0 (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

/-- The smoothed quadrant as a test. -/
def kt (hw : 0 < w) (hm : 0 < m) (N : ℕ) (q : ℂ) : HTest :=
  TestFunction.ofSupportedIn (KK_sub hm)
    (kernelIn (K := KK w N m) (contDiff_ker w N m) (ker_zero hw hm) q)

theorem kt_apply (hw : 0 < w) (hm : 0 < m) (q p : ℂ) : kt hw hm N q p = ker w N m q p := rfl

theorem continuous_kt (hw : 0 < w) (hm : 0 < m) (k : HField) :
    Continuous fun q => k (kt hw hm N q) :=
  (k.continuous.comp (TestFunction.continuous_ofSupportedIn (KK_sub hm))).comp
    (continuous_kernelIn (contDiff_ker w N m) (ker_zero hw hm))

theorem measurable_kt (hw : 0 < w) (hm : 0 < m) :
    Measurable fun p : ℂ × HField => p.2 (kt hw hm N p.1) :=
  measurable_uncurry_of_continuous_of_measurable
    (u := fun (q : ℂ) (k : HField) => k (kt hw hm N q))
    (fun k => continuous_kt hw hm k) (fun _ => LQGMetric.measurable_distOn_apply _)

/-- A distribution passes through the integral over the corners of the quadrants. -/
theorem pair_ker (hw : 0 < w) (hm : 0 < m) (k : HField) {g : ℂ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (F : HTest) (hF : ∀ p, F p = ∫ q, g q * ker w N m q p) :
    k F = ∫ q, g q * k (kt hw hm N q) :=
  apply_integral_kernel (K := KK w N m) k (KK_sub hm) (contDiff_ker w N m) (ker_zero hw hm)
    (ker_bdd hw hm) (fun n => Continuous.integrable_of_hasCompactSupport
      (by fun_prop) hgc.mul_left) F hF

end CriticalFK.P1223
