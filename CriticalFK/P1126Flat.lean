import ThickPoints.QeMoll
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! P1126: collar cutoffs with scaled derivative bounds, and the decay of a flat test near the
set where all its derivatives vanish. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Convolution
namespace CriticalFK.P1126

/-- Cutoffs `η` which are one near `K`, vanish away from `K`, and whose `j`-th derivative is
at most `B j / δ ^ j`, with constants independent of `K` and `δ`. -/
theorem exists_collar : ∃ B : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧ ∀ (K : Set ℂ) (δ : ℝ), 0 < δ →
    ∃ η : ℂ → ℝ, ContDiff ℝ ∞ η ∧ (∀ x ∈ thickening (δ / 2) K, η x = 1) ∧
      (∀ x ∉ cthickening (3 * δ) K, η x = 0) ∧
      ∀ j x, ‖iteratedFDeriv ℝ j η x‖ ≤ B j * (δ⁻¹) ^ j := by
  let φ : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : ℂ → ℝ := φ.normed volume
  have hfc : HasCompactSupport f := φ.hasCompactSupport_normed
  have hfs : ContDiff ℝ ∞ f := φ.contDiff_normed
  have hf1 : ∫ y, f y = 1 := φ.integral_normed
  have hf0 : ∀ y, 1 / 2 ≤ ‖y‖ → f y = 0 := by
    intro y hy
    by_contra h
    have h1 : y ∈ Function.support f := h
    rw [φ.support_normed_eq, mem_ball_zero_iff] at h1
    exact absurd h1 (not_lt.2 hy)
  refine ⟨fun j => ∫ y, ‖iteratedFDeriv ℝ j f y‖,
    fun j => integral_nonneg fun _ => norm_nonneg _, fun K δ hδ => ?_⟩
  have hi : 0 < δ⁻¹ := inv_pos.2 hδ
  have hscale : ∀ F : ℂ → ℝ, ∫ y, F (δ⁻¹ • y) = δ ^ 2 * ∫ y, F y := by
    intro F
    rw [Measure.integral_comp_smul, Complex.finrank_real_complex, inv_pow, inv_inv,
      abs_of_pos (by positivity), smul_eq_mul]
  let fd : ℂ → ℝ := fun y => (δ⁻¹) ^ 2 * f (δ⁻¹ • y)
  have hfd0 : ∀ y, δ / 2 ≤ ‖y‖ → fd y = 0 := by
    intro y hy
    have : f (δ⁻¹ • y) = 0 := by
      apply hf0
      rw [norm_smul, Real.norm_of_nonneg hi.le, inv_mul_eq_div, le_div_iff₀ hδ]
      linarith
    simp only [fd, this, mul_zero]
  have hfdc : HasCompactSupport fd := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (δ / 2)) ?_
    intro y hy
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hy (hfd0 y (not_le.1 h).le)
  have hcs : ContDiff ℝ ∞ (fun y : ℂ => f (δ⁻¹ • y)) := hfs.comp (contDiff_const_smul _)
  have hfds : ContDiff ℝ ∞ fd := contDiff_const.mul hcs
  have hfd1 : ∫ y, fd y = 1 := by
    simp only [fd]
    rw [integral_const_mul, hscale f, hf1]
    field_simp
  have hfdj : ∀ j, ∫ y, ‖iteratedFDeriv ℝ j fd y‖ = (∫ y, ‖iteratedFDeriv ℝ j f y‖) * (δ⁻¹) ^ j := by
    intro j
    have e : ∀ y, ‖iteratedFDeriv ℝ j fd y‖ =
        (δ⁻¹) ^ 2 * (δ⁻¹) ^ j * ‖iteratedFDeriv ℝ j f (δ⁻¹ • y)‖ := by
      intro y
      have h1 : fd = (δ⁻¹) ^ 2 • fun y : ℂ => f (δ⁻¹ • y) := rfl
      have hj : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
      rw [h1, iteratedFDeriv_const_smul_apply (hcs.of_le hj).contDiffAt,
        iteratedFDeriv_comp_const_smul _ (hfs.of_le hj), norm_smul, norm_smul,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_assoc]
    simp only [e]
    rw [integral_const_mul, hscale fun y => ‖iteratedFDeriv ℝ j f y‖]
    field_simp
  let g : ℂ → ℝ := fun x => (thickenedIndicator hδ (cthickening δ K) x : ℝ)
  have hgc : Continuous g :=
    NNReal.continuous_coe.comp (thickenedIndicator hδ (cthickening δ K)).continuous
  have hg1 : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast thickenedIndicator_le_one hδ (cthickening δ K) x
  let η : ℂ → ℝ := fd ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hη : ∀ x c, (∀ y, ‖y‖ < δ / 2 → g (x - y) = c) → η x = c := by
    intro x c h
    have e : ∀ y, fd y • g (x - y) = fd y * c := by
      intro y
      rcases lt_or_ge ‖y‖ (δ / 2) with hy | hy
      · rw [h y hy, smul_eq_mul]
      · rw [hfd0 y hy, zero_smul, zero_mul]
    change ∫ y, fd y • g (x - y) = c
    simp only [e]
    rw [integral_mul_const, hfd1, one_mul]
  refine ⟨η, hfdc.contDiff_convolution_left _ hfds hgc.locallyIntegrable, ?_, ?_, ?_⟩
  · intro x hx
    apply hη
    intro y hy
    have h1 : x - y ∈ cthickening δ K := by
      obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx
      refine thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨z, hz, ?_⟩)
      rw [dist_eq_norm] at hxz ⊢
      calc ‖x - y - z‖ = ‖(x - z) - y‖ := by ring_nf
        _ ≤ ‖x - z‖ + ‖y‖ := norm_sub_le _ _
        _ < δ := by linarith
    simp only [g, thickenedIndicator_one hδ _ h1, NNReal.coe_one]
  · intro x hx
    apply hη
    intro y hy
    have h1 : x - y ∉ thickening δ (cthickening δ K) := by
      intro h
      obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 (thickening_cthickening_subset δ hδ.le K h)
      refine hx (thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨z, hz, ?_⟩))
      rw [dist_eq_norm] at hxz ⊢
      calc ‖x - z‖ = ‖(x - y - z) + y‖ := by ring_nf
        _ ≤ ‖x - y - z‖ + ‖y‖ := norm_add_le _ _
        _ < 3 * δ := by linarith
    simp only [g, thickenedIndicator_zero hδ _ h1, NNReal.coe_zero]
  · intro j x
    rw [← hfdj j]
    exact ThickPoints.Qe.norm_iteratedFDeriv_convolution_le j _ fd g hfdc hfds hgc hg1
      ContinuousLinearMap.opNorm_lsmul_le x

/-- A smooth compactly supported function decays to every order near a point where all its
derivatives vanish, uniformly in the point. -/
theorem flat_decay {φ : ℂ → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (N : ℕ) :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, (∀ i, iteratedFDeriv ℝ i φ y = 0) →
      ∀ x, ‖iteratedFDeriv ℝ k φ x‖ ≤ C * ‖x - y‖ ^ N := by
  induction N with
  | zero =>
    intro k
    have hk : Continuous (iteratedFDeriv ℝ k φ) :=
      hs.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨C, hC⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous hk
    refine ⟨C, (norm_nonneg _).trans (hC 0), fun y _ x => ?_⟩
    simpa using hC x
  | succ N ih =>
    intro k
    obtain ⟨C, hC, h⟩ := ih (k + 1)
    refine ⟨C, hC, fun y hy x => ?_⟩
    have hd : Differentiable ℝ (iteratedFDeriv ℝ k φ) :=
      hs.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top k)
    have h1 := (convex_closedBall y ‖x - y‖).norm_image_sub_le_of_norm_fderiv_le
      (f := iteratedFDeriv ℝ k φ) (𝕜 := ℝ) (C := C * ‖x - y‖ ^ N) (x := y) (y := x)
      (fun z _ => hd z) (fun z hz => by
        rw [norm_fderiv_iteratedFDeriv]
        refine (h y hy z).trans ?_
        rw [mem_closedBall, dist_eq_norm] at hz
        gcongr)
      (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
    rw [hy k, sub_zero] at h1
    calc _ ≤ _ := h1
      _ = C * ‖x - y‖ ^ (N + 1) := by ring

/-- The part of a flat function inside a thin collar is small with all its derivatives. -/
theorem collar_small {φ : ℂ → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {K : Set ℂ} (hK : ∀ y ∈ K, ∀ i, iteratedFDeriv ℝ i φ y = 0) {B : ℕ → ℝ} (hB : ∀ j, 0 ≤ B j)
    (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) (η : ℂ → ℝ), 0 < δ → δ ≤ 1 → ContDiff ℝ ∞ η →
      (∀ x ∉ cthickening (3 * δ) K, η x = 0) →
      (∀ j x, ‖iteratedFDeriv ℝ j η x‖ ≤ B j * (δ⁻¹) ^ j) →
      ∀ x, ‖iteratedFDeriv ℝ k (fun z => η z * φ z) x‖ ≤ C * δ := by
  choose C hC h using flat_decay hs hc (k + 1)
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i * (C (k - i) * 4 ^ (k + 1)),
    Finset.sum_nonneg fun i _ => by have := hB i; have := hC (k - i); positivity, ?_⟩
  intro δ η hδ hδ1 hηs hη0 hηB x
  refine (norm_iteratedFDeriv_mul_le hηs hs x (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hBi := hB i
  have hCi := hC (k - i)
  by_cases hx : x ∈ cthickening (3 * δ) K
  · obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1
      (cthickening_subset_thickening' (by positivity : 0 < 4 * δ) (by linarith) K hx)
    rw [dist_eq_norm] at hxy
    have h2 : ‖iteratedFDeriv ℝ (k - i) φ x‖ ≤ C (k - i) * (4 * δ) ^ (k + 1) :=
      (h (k - i) y (hK y hy) x).trans (by gcongr)
    have h3 : (δ⁻¹) ^ i * δ ^ (k + 1) ≤ δ := by
      have e : (δ⁻¹) ^ i * δ ^ (k + 1) = δ ^ (k - i) * δ := by
        rw [show k + 1 = i + (k - i + 1) by omega, pow_add, ← mul_assoc, ← mul_pow,
          inv_mul_cancel₀ hδ.ne', one_pow, one_mul, pow_succ]
      rw [e]
      exact mul_le_of_le_one_left hδ.le (pow_le_one₀ hδ.le hδ1)
    calc _ ≤ (k.choose i : ℝ) * (B i * (δ⁻¹) ^ i) * (C (k - i) * (4 * δ) ^ (k + 1)) := by
          gcongr; exact hηB i x
      _ = (k.choose i : ℝ) * B i * (C (k - i) * 4 ^ (k + 1)) * ((δ⁻¹) ^ i * δ ^ (k + 1)) := by
          rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  · have h0 : iteratedFDeriv ℝ i η x = 0 := by
      by_contra hne
      refine hx (closure_minimal (fun z hz => ?_) isClosed_cthickening
        (support_iteratedFDeriv_subset (𝕜 := ℝ) i hne))
      by_contra hz'
      exact hz (hη0 z hz')
    rw [h0, norm_zero, mul_zero, zero_mul]
    positivity

end CriticalFK.P1126
