import MoT.S06O2A

/-! P155, part 3: the vertical smear of a test function, and pairings of a distribution with the translates of a kernel. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal Real ContDiff
namespace CriticalFK.P155

/-- The vertical smear. -/
def vsm (m : ℝ → ℝ) (φ : ℂ → ℝ) (z : ℂ) : ℝ := ∫ h, m h * φ (z - (h : ℂ) * Complex.I)

variable {m : ℝ → ℝ} (hm : Continuous m) (hc : HasCompactSupport m) {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)

theorem vsm_zero {φ : ℂ → ℝ} {z : ℂ} (h : ∀ h, m h ≠ 0 → φ (z - (h : ℂ) * Complex.I) = 0) : vsm m φ z = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
  by_cases h0 : m t = 0
  · simp [h0]
  · simp [h t h0]

include hm hc hφ hφc in
theorem vsm_smooth : ContDiff ℝ ∞ (vsm m φ) := by
  have hw : Continuous fun ξ : ℂ => m ξ.re * S06O2.side.normed volume ξ.im :=
    (hm.comp Complex.continuous_re).mul (S06O2.side.continuous_normed.comp Complex.continuous_im)
  have hwc : HasCompactSupport fun ξ : ℂ => m ξ.re * S06O2.side.normed volume ξ.im := by
    refine HasCompactSupport.intro (hc.isCompact.reProdIm (S06O2.side.hasCompactSupport_normed (μ := volume)).isCompact) fun ξ hξ => ?_
    by_contra h
    exact hξ (Complex.mem_reProdIm.2 ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport (S06O2.side.normed volume) (right_ne_zero_of_mul h)⟩)
  have hk : ContDiff ℝ ∞ (Function.uncurry fun ξ x : ℂ => φ (x - (ξ.re : ℂ) * Complex.I)) := by
    refine hφ.comp (contDiff_snd.sub (ContDiff.mul ?_ contDiff_const))
    exact Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_fst)
  have h := InteractingSLE.Sobolev.contDiff_integral_kernel hk (fun i => ?_)
    (g := fun ξ : ℂ => m ξ.re * S06O2.side.normed volume ξ.im) fun n =>
      (Continuous.mul (by fun_prop) hw).integrable_of_hasCompactSupport hwc.mul_left
  · refine (congrArg (ContDiff ℝ ∞) (funext fun x => ?_)).mp h
    rw [show vsm m φ x = ∫ s : ℝ, m s * φ (x - (s : ℂ) * Complex.I) from rfl, ← S06O2.integral_side]
    exact integral_congr_ae (ae_of_all _ fun ξ => by ring)
  · obtain ⟨C, hC⟩ := (hφc.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
      (hφ.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    refine ⟨C, fun ξ x => ?_⟩
    rw [show (fun x : ℂ => φ (x - (ξ.re : ℂ) * Complex.I)) = fun x => φ (x - (ξ.re : ℂ) * Complex.I) from rfl]
    have e := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := φ) i ((ξ.re : ℂ) * Complex.I) x
    rw [e]
    exact (hC _).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (hC 0)) (one_le_pow₀ (by linarith [norm_nonneg ξ])))

/-- Fubini for the smear. -/
theorem vsm_pair {f φ : ℂ → ℝ} (hm : Continuous m) (hc : HasCompactSupport m) (hf : Continuous f) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) : ∫ z, f z * vsm m φ z = ∫ z, (∫ h, m h * f (z + (h : ℂ) * Complex.I)) * φ z := by
  have F1 : Integrable (Function.uncurry fun (z : ℂ) (h : ℝ) => f z * (m h * φ (z - (h : ℂ) * Complex.I))) (volume.prod volume) := by
    refine Continuous.integrable_of_hasCompactSupport (by simp only [Function.uncurry_def]; fun_prop) ?_
    have hK : IsCompact ((fun p : ℂ × ℝ => (p.1 + (p.2 : ℂ) * Complex.I, p.2)) '' (tsupport φ ×ˢ tsupport m)) :=
      (hφc.isCompact.prod hc.isCompact).image (by fun_prop)
    refine HasCompactSupport.intro hK fun p hp => ?_
    simp only [Function.uncurry_def]
    by_cases h2 : m p.2 = 0
    · rw [h2]; ring
    by_cases h3 : φ (p.1 - (p.2 : ℂ) * Complex.I) = 0
    · rw [h3]; ring
    exact absurd ⟨(p.1 - (p.2 : ℂ) * Complex.I, p.2), ⟨subset_tsupport _ h3, subset_tsupport _ h2⟩, by simp⟩ hp
  have F2 : Integrable (Function.uncurry fun (z : ℂ) (h : ℝ) => m h * f (z + (h : ℂ) * Complex.I) * φ z) (volume.prod volume) := by
    refine Continuous.integrable_of_hasCompactSupport (by simp only [Function.uncurry_def]; fun_prop) ?_
    refine HasCompactSupport.intro (hφc.isCompact.prod hc.isCompact) fun p hp => ?_
    simp only [Function.uncurry_def]
    by_cases h2 : φ p.1 = 0
    · rw [h2]; ring
    by_cases h3 : m p.2 = 0
    · rw [h3]; ring
    exact absurd ⟨subset_tsupport _ h2, subset_tsupport _ h3⟩ hp
  calc _ = ∫ z, ∫ h : ℝ, f z * (m h * φ (z - (h : ℂ) * Complex.I)) := by simp only [vsm, integral_const_mul]
    _ = ∫ h : ℝ, ∫ z, f z * (m h * φ (z - (h : ℂ) * Complex.I)) := integral_integral_swap F1
    _ = ∫ h : ℝ, ∫ z, m h * f (z + (h : ℂ) * Complex.I) * φ z := by
        refine integral_congr_ae (ae_of_all _ fun h => ?_)
        refine (integral_add_right_eq_self (fun z : ℂ => f z * (m h * φ (z - (h : ℂ) * Complex.I))) ((h : ℂ) * Complex.I)).symm.trans ?_
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp; ring
    _ = ∫ z, ∫ h : ℝ, m h * f (z + (h : ℂ) * Complex.I) * φ z := (integral_integral_swap F2).symm
    _ = _ := by simp only [integral_mul_const]

theorem vsm_adj_cont {f : ℂ → ℝ} (hm : Continuous m) (hc : HasCompactSupport m) (hf : Continuous f) :
    Continuous fun z => ∫ h, m h * f (z + (h : ℂ) * Complex.I) := by
  have h := continuous_parametric_integral_of_continuous (μ := volume) (f := fun (z : ℂ) (h : ℝ) => m h * f (z + (h : ℂ) * Complex.I))
    (by simp only [Function.uncurry_def]; fun_prop) hc.isCompact
  refine (congrArg Continuous (funext fun z => ?_)).mp h
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun h hh => by rw [image_eq_zero_of_notMem_tsupport hh, zero_mul]

/-- The mean of a smear over a vertical line. -/
theorem vsm_line {φ : ℂ → ℝ} (hm : Continuous m) (hc : HasCompactSupport m) (h1 : ∫ h, m h = 1) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (x : ℝ) : ∫ y : ℝ, vsm m φ (x + (y : ℂ) * Complex.I) = ∫ y : ℝ, φ (x + (y : ℂ) * Complex.I) := by
  have F1 : Integrable (Function.uncurry fun (y h : ℝ) => m h * φ (x + (y : ℂ) * Complex.I - (h : ℂ) * Complex.I)) (volume.prod volume) := by
    refine Continuous.integrable_of_hasCompactSupport (by simp only [Function.uncurry_def]; fun_prop) ?_
    have hK : IsCompact ((fun p : ℂ × ℝ => (p.1.im + p.2, p.2)) '' (tsupport φ ×ˢ tsupport m)) :=
      (hφc.isCompact.prod hc.isCompact).image (by fun_prop)
    refine HasCompactSupport.intro hK fun p hp => ?_
    simp only [Function.uncurry_def]
    by_cases h2 : m p.2 = 0
    · rw [h2, zero_mul]
    by_cases h3 : φ (x + (p.1 : ℂ) * Complex.I - (p.2 : ℂ) * Complex.I) = 0
    · rw [h3, mul_zero]
    exact absurd ⟨(x + (p.1 : ℂ) * Complex.I - (p.2 : ℂ) * Complex.I, p.2), ⟨subset_tsupport _ h3, subset_tsupport _ h2⟩, by simp⟩ hp
  calc _ = ∫ h : ℝ, ∫ y : ℝ, m h * φ (x + (y : ℂ) * Complex.I - (h : ℂ) * Complex.I) := integral_integral_swap F1
    _ = ∫ h : ℝ, m h * ∫ y : ℝ, φ (x + (y : ℂ) * Complex.I) := by
        refine integral_congr_ae (ae_of_all _ fun h => ?_)
        show ∫ y : ℝ, m h * φ (x + (y : ℂ) * Complex.I - (h : ℂ) * Complex.I) = _
        rw [integral_const_mul]
        congr 1
        refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) (integral_sub_right_eq_self (fun y : ℝ => φ (x + (y : ℂ) * Complex.I)) h)
        show φ _ = φ _
        congr 1; push_cast; ring
    _ = _ := by rw [integral_mul_const, h1, one_mul]

/-- **A distribution against the convolution with a smooth kernel.** -/
theorem kernel_pair {U : Window} (T : Fld U) {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (h0 : ∀ t, δ < ‖t‖ → η t = 0) {z₀ : ℂ} (hU : Metric.closedBall z₀ (r + 2 * δ) ⊆ points U) :
    ∃ e : ℂ → ℝ, Continuous e ∧ ∀ φ : ℂ → ℝ, Continuous φ → (∀ z, φ z ≠ 0 → z ∈ Metric.closedBall z₀ r) →
      ∀ F : Test U, (∀ x, F x = ∫ t, η t * φ (x - t)) → T F = ∫ z, e z * φ z := by
  let χ : ContDiffBump z₀ := ⟨r, r + δ, hr, by linarith⟩
  let k : ℂ → ℂ → ℝ := fun ξ x => χ ξ * η (x - ξ)
  have hk : ContDiff ℝ ∞ (Function.uncurry k) :=
    (χ.contDiff.comp contDiff_fst).mul (hη.comp (contDiff_snd.sub contDiff_fst))
  let K : TopologicalSpace.Compacts ℂ := ⟨Metric.closedBall z₀ (r + 2 * δ), isCompact_closedBall _ _⟩
  have hkK : ∀ ξ x, x ∉ K → k ξ x = 0 := fun ξ x hx => by
    have hx' : r + 2 * δ < dist x z₀ := not_le.1 hx
    by_cases h1 : r + δ ≤ dist ξ z₀
    · show χ ξ * _ = 0
      rw [χ.zero_of_le_dist h1, zero_mul]
    · show _ * η _ = 0
      rw [h0 _ ?_, mul_zero]
      rw [← dist_eq_norm]
      linarith [dist_triangle x ξ z₀, not_le.1 h1]
  have hcs : HasCompactSupport (Function.uncurry k) := by
    refine HasCompactSupport.intro ((isCompact_closedBall z₀ (r + δ)).prod K.isCompact) fun p hp => ?_
    by_cases h1 : p.2 ∈ K
    · have h2 : p.1 ∉ Metric.closedBall z₀ (r + δ) := fun h => hp ⟨h, h1⟩
      show χ p.1 * _ = 0
      rw [χ.zero_of_le_dist (not_le.1 h2).le, zero_mul]
    · exact hkK p.1 p.2 h1
  have hbd : ∀ i : ℕ, ∃ C, ∀ ξ x, ‖iteratedFDeriv ℝ i (k ξ) x‖ ≤ C * (1 + ‖ξ‖) ^ i := fun i => by
    obtain ⟨C, hC⟩ := (hcs.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
      (hk.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    refine ⟨C, fun ξ x => (InteractingSLE.Sobolev.norm_iteratedFDeriv_kernel_le hk i ξ x).trans ((hC (ξ, x)).trans ?_)⟩
    exact le_mul_of_one_le_right ((norm_nonneg _).trans (hC (ξ, x))) (one_le_pow₀ (by linarith [norm_nonneg ξ]))
  refine ⟨fun ξ => T (TestFunction.ofSupportedIn hU (InteractingSLE.Sobolev.kernelIn hk hkK ξ)),
    (InteractingSLE.Sobolev.restrictIn T hU).continuous.comp (InteractingSLE.Sobolev.continuous_kernelIn hk hkK), fun φ hφ hs F hF => ?_⟩
  have hφc : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall z₀ r) fun z hz => by
    by_contra h; exact hz (hs z h)
  have h := InteractingSLE.Sobolev.apply_integral_kernel T hU hk hkK hbd (g := φ) (fun n =>
    (Continuous.mul (by fun_prop) hφ).integrable_of_hasCompactSupport hφc.mul_left) F fun x => by
      rw [hF, ← integral_sub_left_eq_self _ volume x]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      show η (x - ξ) * φ (x - (x - ξ)) = φ ξ * (χ ξ * η (x - ξ))
      rw [sub_sub_cancel]
      by_cases h1 : φ ξ = 0
      · rw [h1]; ring
      · rw [χ.one_of_mem_closedBall (hs ξ h1)]; ring
  rw [h]
  exact integral_congr_ae (ae_of_all _ fun ξ => mul_comm _ _)
end CriticalFK.P155
