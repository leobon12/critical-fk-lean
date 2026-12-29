import LQGMetric.Field.CircleAvgKolm
import LQGMetric.Field.CircleAvgAffine

/-! Scale mollifiers, adapted from MatedCRTHarmonic/LQGCoord/ScaleBump. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set Metric TopologicalSpace
open scoped Distributions BoundedContinuousFunction Real
namespace CriticalFK.P40.Scale
open LQGMetric LQGMetric.CircleAvg LQGMetric.TestIntegral
abbrev psi0 : TestC := bumpTest 0 0

/-- The mollifier at scale `s` centred at `x`: `y ↦ s⁻² ψ₀((y − x)/s)` (LQGMetric's `affTest`;
junk `0` for `s = 0`). -/
def bumpS (s : ℝ) (x : ℂ) : TestC := affTest s x psi0

lemma bumpS_apply {s : ℝ} (hs : s ≠ 0) (x y : ℂ) :
    bumpS s x y = (s ^ 2)⁻¹ * psi0 ((y - x) / s) := by
  simp [bumpS, affTest, testAffinePull_apply s x hs]

lemma bumpS_zero (x : ℂ) : bumpS 0 x = 0 := by
  ext y
  simp [bumpS, affTest, testAffinePull]

lemma psi0_eq_zero {v : ℂ} (hv : 1 ≤ ‖v‖) : psi0 v = 0 :=
  bumpTest_eq_zero 0 (by rwa [dist_zero_right])

lemma psi0_nonneg (v : ℂ) : 0 ≤ psi0 v := bumpTest_nonneg 0 0 v

lemma integral_psi0 : ∫ v, psi0 v = 1 := integral_bumpTest' 0 0

lemma bumpS_nonneg (s : ℝ) (x y : ℂ) : 0 ≤ bumpS s x y := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [bumpS_zero]; simp
  · rw [bumpS_apply hs]; exact mul_nonneg (by positivity) (psi0_nonneg _)

lemma bumpS_eq_zero (s : ℝ) {x y : ℂ} (h : |s| ≤ dist y x) : bumpS s x y = 0 := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [bumpS_zero]; simp
  · rw [bumpS_apply hs, psi0_eq_zero, mul_zero]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, le_div_iff₀ (abs_pos.mpr hs), one_mul,
      ← dist_eq_norm]
    exact h

lemma integral_bumpS {s : ℝ} (hs : 0 < s) (x : ℂ) : ∫ y, bumpS s x y = 1 := by
  rw [bumpS, integral_affTest hs, integral_psi0]

/-- translation structure of the scale-`s` mollifiers -/
lemma bumpS_eq_sub (s : ℝ) (x y : ℂ) : bumpS s x y = bumpS s 0 (y - x) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [bumpS_zero]
  · rw [bumpS_apply hs, bumpS_apply hs, sub_zero]

lemma bumpS_comm (s : ℝ) (x y : ℂ) : bumpS s x y = bumpS s y x := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [bumpS_zero]
  · rw [bumpS_apply hs, bumpS_apply hs]
    have h := (bumpAt 0 0).neg ((y - x) / s)
    rw [show -((y - x) / (s : ℂ)) = (x - y) / s by ring] at h
    simp only [psi0, bumpTest_apply, ContDiffBump.normed_def, h]

/-- The dyadic mollifiers are the scale-`2^{-n}` mollifiers. -/
lemma bumpS_dyadic (n : ℕ) (x : ℂ) : bumpS ((2 : ℝ)⁻¹ ^ n) x = bumpTest n x := by
  set s : ℝ := (2 : ℝ)⁻¹ ^ n with hs_def
  have hs : 0 < s := by positivity
  -- pointwise proportionality of the two unnormalized bumps
  have hbase : ∀ y, bumpAt n x y = bumpAt 0 0 ((y - x) / s) := by
    intro y
    rw [ContDiffBump.apply, ContDiffBump.apply]
    simp only [bumpAt, sub_zero]
    congr 1
    · rw [pow_succ]; field_simp; norm_num
    · simp only [Complex.real_smul, hs_def]
      push_cast
      field_simp
      ring
  have hI0 : 0 < ∫ v, bumpAt 0 0 v := (bumpAt 0 0).integral_pos
  have hprop : ∀ y, bumpS s x y = ((s ^ 2)⁻¹ / ∫ v, bumpAt 0 0 v) * bumpAt n x y := by
    intro y
    rw [bumpS_apply hs.ne', hbase, bumpTest_apply, ContDiffBump.normed_def]
    ring
  have hint : ∫ y, bumpS s x y = ((s ^ 2)⁻¹ / ∫ v, bumpAt 0 0 v) * ∫ y, bumpAt n x y := by
    simp_rw [hprop]
    rw [integral_const_mul]
  rw [integral_bumpS hs] at hint
  have hIn : 0 < ∫ y, bumpAt n x y := (bumpAt n x).integral_pos
  ext y
  rw [hprop, bumpTest_apply, ContDiffBump.normed_def]
  have hc : (s ^ 2)⁻¹ / ∫ v, bumpAt 0 0 v = 1 / ∫ y, bumpAt n x y := by
    field_simp at hint ⊢
    linarith
  rw [hc]
  ring


/-- the compact `closedBall w (|ρ| + |s|)` -/
def ballKS (w : ℂ) (ρ s : ℝ) : Compacts ℂ :=
  ⟨closedBall w (|ρ| + |s|), isCompact_closedBall _ _⟩

lemma support_bumpS_circle (s : ℝ) (w : ℂ) (ρ θ : ℝ) :
    Function.support (bumpS s (circleMap w ρ θ)) ⊆ (ballKS w ρ s : Set ℂ) := by
  intro y hy
  by_contra hK
  apply hy
  apply bumpS_eq_zero
  have h1 : |ρ| + |s| < dist y w := by simpa [ballKS] using hK
  have h2 : dist (circleMap w ρ θ) w = |ρ| := by simp [dist_eq_norm, circleMap_sub_center]
  linarith [dist_triangle y (circleMap w ρ θ) w]

/-- the curve `θ ↦ bumpS s (w + ρ e^{iθ})` in `𝓓_K` -/
def bumpCurveS (s : ℝ) (w : ℂ) (ρ : ℝ) (θ : ℝ) : 𝓓^{⊤}_{ballKS w ρ s}(ℂ, ℝ) :=
  ContDiffMapSupportedIn.of_support_subset (bumpS s (circleMap w ρ θ)).contDiff
    (support_bumpS_circle s w ρ θ)

lemma iteratedFDeriv_bumpS (s : ℝ) (x : ℂ) (i : ℕ) (y : ℂ) :
    iteratedFDeriv ℝ i (bumpS s x) y = iteratedFDeriv ℝ i (bumpS s 0) (y - x) := by
  have : (bumpS s x : ℂ → ℝ) = fun y => bumpS s 0 (y + -x) := by
    funext y; rw [bumpS_eq_sub, sub_eq_add_neg]
  rw [this, iteratedFDeriv_comp_add_right, sub_eq_add_neg]

lemma continuous_bumpCurveS (s : ℝ) (w : ℂ) (ρ : ℝ) : Continuous (bumpCurveS s w ρ) := by
  rw [ContDiffMapSupportedIn.continuous_iff_comp]
  intro i
  set G := iteratedFDeriv ℝ i (bumpS s 0 : ℂ → ℝ)
  have hGc : Continuous G := (bumpS s 0).contDiff.continuous_iteratedFDeriv
    (by exact_mod_cast le_top)
  have hGu : UniformContinuous G :=
    ((bumpS s 0).hasCompactSupport.iteratedFDeriv i).uniformContinuous_of_continuous hGc
  have hval : ∀ θ y, (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i (bumpCurveS s w ρ θ)) y =
      G (y - circleMap w ρ θ) := by
    intro θ y
    rw [ContDiffMapSupportedIn.structureMapCLM_top_apply]
    exact iteratedFDeriv_bumpS s _ i y
  rw [Metric.continuous_iff]
  intro θ₀ ε hε
  obtain ⟨δ, hδ, hG⟩ := Metric.uniformContinuous_iff.mp hGu (ε / 2) (by positivity)
  obtain ⟨η, hη, hc⟩ := Metric.continuous_iff.mp (continuous_circleMap w ρ) θ₀ δ hδ
  refine ⟨η, hη, fun θ hθ => ?_⟩
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity)).mpr fun y => ?_)
    (half_lt_self hε)
  simp only [Function.comp_apply, hval]
  refine (hG ?_).le
  rw [dist_eq_norm, sub_sub_sub_cancel_left, ← dist_eq_norm']
  exact hc θ hθ

lemma bumpCurveS_eq (s : ℝ) (w : ℂ) (ρ θ : ℝ) :
    TestFunction.ofSupportedIn (subset_univ _) (bumpCurveS s w ρ θ) =
      bumpS s (circleMap w ρ θ) := by
  ext y; rfl

lemma exists_circBumpS (s : ℝ) (w : ℂ) (ρ : ℝ) :
    ∃ I : 𝓓^{⊤}_{ballKS w ρ s}(ℂ, ℝ),
      (∀ y, I y = ∫ θ in (0 : ℝ)..2 * Real.pi, bumpCurveS s w ρ θ y) ∧
      ∀ T : 𝓓^{⊤}_{ballKS w ρ s}(ℂ, ℝ) →L[ℝ] ℝ,
        T I = ∫ θ in (0 : ℝ)..2 * Real.pi, T (bumpCurveS s w ρ θ) :=
  exists_testIntegral 0 (2 * Real.pi) (continuous_bumpCurveS s w ρ)

/-- `σ_{w,ρ} * ψ_s` as a test function: the circle average over `∂B(w, ρ)` of `x ↦ bumpS s x`. -/
def circBumpS (s : ℝ) (w : ℂ) (ρ : ℝ) : TestC :=
  (2 * Real.pi)⁻¹ • TestFunction.ofSupportedIn (subset_univ _) (exists_circBumpS s w ρ).choose

lemma circBumpS_apply (s : ℝ) (w : ℂ) (ρ : ℝ) (y : ℂ) :
    circBumpS s w ρ y = Real.circleAverage (fun x => bumpS s x y) w ρ := by
  rw [Real.circleAverage_def]
  show (2 * Real.pi)⁻¹ * (exists_circBumpS s w ρ).choose y = _
  rw [(exists_circBumpS s w ρ).choose_spec.1 y, smul_eq_mul]
  rfl

lemma comp_bumpCurveS (T : DistC) (s : ℝ) (w : ℂ) (ρ θ : ℝ) :
    (T.comp (TestFunction.ofSupportedInCLM ℝ (subset_univ _))) (bumpCurveS s w ρ θ) =
      T (bumpS s (circleMap w ρ θ)) := by
  show T (TestFunction.ofSupportedIn (subset_univ _) (bumpCurveS s w ρ θ)) = _
  rw [bumpCurveS_eq]

/-- **Circle averages of the scale-`s` mollified field are pairings.** -/
theorem circleAverage_pairingS (T : DistC) (s : ℝ) (w : ℂ) (ρ : ℝ) :
    Real.circleAverage (fun x => T (bumpS s x)) w ρ = T (circBumpS s w ρ) := by
  rw [circBumpS, map_smul, Real.circleAverage_def]
  have := (exists_circBumpS s w ρ).choose_spec.2
    (T.comp (TestFunction.ofSupportedInCLM ℝ (subset_univ _)))
  simp_rw [comp_bumpCurveS] at this
  rw [← this]
  rfl

/-- The dyadic case: `circBumpS 2^{-n} = circBump n`. -/
lemma circBumpS_dyadic (n : ℕ) (w : ℂ) (ρ : ℝ) :
    circBumpS ((2 : ℝ)⁻¹ ^ n) w ρ = circBump n w ρ := by
  ext y
  rw [circBumpS_apply, circBump_apply]
  simp_rw [bumpS_dyadic]

lemma circBumpS_nonneg (s : ℝ) (w : ℂ) (ρ : ℝ) (y : ℂ) : 0 ≤ circBumpS s w ρ y := by
  rw [circBumpS_apply, Real.circleAverage_def]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) ?_)
  intro θ _
  exact bumpS_nonneg _ _ _

lemma integral_circBumpS {s : ℝ} (hs : 0 < s) (w : ℂ) (ρ : ℝ) : ∫ y, circBumpS s w ρ y = 1 := by
  have h := circleAverage_pairingS (ofCont (ContinuousMap.const ℂ 1)) s w ρ
  simp only [ofCont_apply, ContinuousMap.const_apply, mul_one] at h
  simp_rw [integral_bumpS hs] at h
  rw [← h, Real.circleAverage_const]

/-- The mollified circle average of `T` at scale `s`: `⨍_{∂B(w,ρ)} T(bumpS s ·)`. -/
def mollAvgS (T : DistC) (s : ℝ) (w : ℂ) (ρ : ℝ) : ℝ :=
  Real.circleAverage (fun x => T (bumpS s x)) w ρ

lemma mollAvgS_eq (T : DistC) (s : ℝ) (w : ℂ) (ρ : ℝ) :
    mollAvgS T s w ρ = T (circBumpS s w ρ) :=
  circleAverage_pairingS T s w ρ

lemma mollAvgS_dyadic (T : DistC) (n : ℕ) (w : ℂ) (ρ : ℝ) :
    mollAvgS T ((2 : ℝ)⁻¹ ^ n) w ρ = mollAvg T n w ρ := by
  simp only [mollAvgS, mollAvg]
  simp_rw [bumpS_dyadic]


end CriticalFK.P40.Scale
