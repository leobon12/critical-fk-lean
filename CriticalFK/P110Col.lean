import MoT.S06O2A
import CriticalFK.P110Smear

/-! P110: a distribution on the strip commutes with the integral of a kernel along a vertical segment, and the modes
`cos (n y)` are small on such integrals. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Real ContDiff
namespace CriticalFK.P110

/-- The point `u + i a`. -/
def pp (u a : ℝ) : ℂ := (u : ℂ) + (a : ℂ) * Complex.I

@[simp] theorem pp_re (u a : ℝ) : (pp u a).re = u := by simp [pp]
@[simp] theorem pp_im (u a : ℝ) : (pp u a).im = a := by simp [pp]
theorem pp_cont (u : ℝ) : Continuous (pp u) := by unfold pp; fun_prop

theorem slab (F : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
    ∫ ξ : ℂ, (S.indicator (fun _ => (1 : ℝ)) ξ.re * (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) ξ.im) * F ξ.re =
      ∫ a in S, F a := by
  have h := Complex.volume_preserving_equiv_real_prod.symm.integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding
    (fun ξ : ℂ => (S.indicator (fun _ => (1 : ℝ)) ξ.re * (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) ξ.im) * F ξ.re)
  rw [← h]
  have e : ∀ x : ℝ × ℝ, (S.indicator (fun _ => (1 : ℝ)) (Complex.measurableEquivRealProd.symm x).re *
      (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (Complex.measurableEquivRealProd.symm x).im) *
        F (Complex.measurableEquivRealProd.symm x).re =
      S.indicator F x.1 * (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x.2 := fun x => by
    have h1 : (Complex.measurableEquivRealProd.symm x).re = x.1 := rfl
    have h2 : (Complex.measurableEquivRealProd.symm x).im = x.2 := rfl
    rw [h1, h2]
    by_cases hx : x.1 ∈ S <;> simp [hx, mul_comm]
  simp_rw [e]
  rw [Measure.volume_eq_prod, integral_prod_mul, integral_indicator hS, integral_indicator measurableSet_Ioo]
  simp

/-- **Fubini for a distribution on the strip and a vertical segment.** -/
theorem fubini_col {K : ℂ → ℝ} (hK : ContDiff ℝ ∞ K) {ρ c : ℝ} (hρ : 0 < ρ) (hρc : ρ < c) (hc : c < π / 2)
    (hK0 : ∀ w, ρ < ‖w‖ → K w = 0) (u : ℝ) (φ : ℝ → Test quantumStrip)
    (hφ : ∀ a ∈ Ioo c (π - c), ∀ z, φ a z = K (z - pp u a)) (h : Fld quantumStrip) :
    ∃ Φ : Test quantumStrip, (∀ z, Φ z = ∫ a in Ioo c (π - c), K (z - pp u a)) ∧
      h Φ = ∫ a in Ioo c (π - c), h (φ a) ∧
      AEStronglyMeasurable (fun a => h (φ a)) (volume.restrict (Ioo c (π - c))) := by
  set e := (c - ρ) / 2 with he
  have he0 : 0 < e := by rw [he]; linarith
  let θ : ContDiffBump (π / 2 : ℝ) := ⟨π / 2 - c, π / 2 - c + e, by linarith, by linarith⟩
  let ζ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let k : ℂ → ℂ → ℝ := fun ξ x => θ ξ.re * ζ ξ.im * K (x - pp u ξ.re)
  have hθ : ∀ s : ℝ, s ∉ Icc (c - e) (π - c + e) → θ s = 0 := fun s hs => θ.zero_of_le_dist (by
    show π / 2 - c + e ≤ _
    rw [Real.dist_eq]
    by_contra h'
    have := abs_lt.1 (not_le.1 h')
    exact hs ⟨by linarith [this.1], by linarith [this.2]⟩)
  have hζ : ∀ s : ℝ, 2 < |s| → ζ s = 0 := fun s hs => ζ.zero_of_le_dist (by
    show (2 : ℝ) ≤ _
    rw [Real.dist_eq, sub_zero]; exact hs.le)
  have hk : ContDiff ℝ ∞ (Function.uncurry k) := by
    have e1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    have e2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
    have e3 : ContDiff ℝ ∞ fun p : ℂ × ℂ => pp u p.1.re :=
      contDiff_const.add ((Complex.ofRealCLM.contDiff.comp e1).mul contDiff_const)
    exact ((θ.contDiff.comp e1).mul (ζ.contDiff.comp e2)).mul (hK.comp (contDiff_snd.sub e3))
  have hkz : ∀ ξ x, x ∉ S06O2.rect (|u| + ρ) e → k ξ x = 0 := fun ξ x hx => by
    by_contra h0
    have h1 : θ ξ.re ≠ 0 := fun h' => h0 (by simp only [k]; rw [h', zero_mul, zero_mul])
    have h2 : K (x - pp u ξ.re) ≠ 0 := fun h' => h0 (by simp only [k]; rw [h', mul_zero])
    have h3 : ξ.re ∈ Icc (c - e) (π - c + e) := by_contra fun h' => h1 (hθ _ h')
    have h4 : ‖x - pp u ξ.re‖ ≤ ρ := by_contra fun h' => h2 (hK0 _ (not_le.1 h'))
    have h5 := (Complex.abs_re_le_norm _).trans h4
    have h6 := abs_le.1 ((Complex.abs_im_le_norm _).trans h4)
    rw [Complex.sub_re, pp_re] at h5
    rw [Complex.sub_im, pp_im] at h6
    refine hx (S06O2.mem_rect.2 ⟨?_, ?_, ?_⟩)
    · have := abs_add_le (x.re - u) u
      rw [sub_add_cancel] at this
      linarith
    · have : c - e - ρ = e := by rw [he]; ring
      linarith [h3.1, h6.1]
    · have : c - e - ρ = e := by rw [he]; ring
      linarith [h3.2, h6.2]
  have hbd : ∀ i : ℕ, ∃ C, ∀ ξ x, ‖iteratedFDeriv ℝ i (k ξ) x‖ ≤ C * (1 + ‖ξ‖) ^ i := fun i => by
    have hc' : HasCompactSupport (Function.uncurry k) := by
      refine HasCompactSupport.intro
        (((isCompact_Icc (a := c - e) (b := π - c + e)).reProdIm (isCompact_Icc (a := -2) (b := 2))).prod
          (S06O2.rect (|u| + ρ) e).isCompact) fun p hp => ?_
      by_cases h5 : p.2 ∈ S06O2.rect (|u| + ρ) e
      · have h6 : p.1 ∉ Icc (c - e) (π - c + e) ×ℂ Icc (-2) 2 := fun h7 => hp ⟨h7, h5⟩
        rw [Complex.mem_reProdIm, not_and_or, mem_Icc (a := (-2 : ℝ)), ← abs_le, not_le] at h6
        show θ p.1.re * ζ p.1.im * _ = 0
        rcases h6 with h6 | h6
        · rw [hθ _ h6, zero_mul, zero_mul]
        · rw [hζ _ h6, mul_zero, zero_mul]
      · exact hkz p.1 p.2 h5
    obtain ⟨C, hC⟩ := (hc'.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
      (hk.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    refine ⟨C, fun ξ x => (InteractingSLE.Sobolev.norm_iteratedFDeriv_kernel_le hk i ξ x).trans
      ((hC (ξ, x)).trans ?_)⟩
    exact le_mul_of_one_le_right ((norm_nonneg _).trans (hC (ξ, x)))
      (one_le_pow₀ (by linarith [norm_nonneg ξ]))
  let S := Ioo c (π - c)
  let g : ℂ → ℝ := fun ξ => S.indicator (fun _ => (1 : ℝ)) ξ.re * (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) ξ.im
  have hgS : ∀ ξ, ξ ∈ S ×ℂ Ioo 0 1 → g ξ = 1 := fun ξ hξ => by
    have := Complex.mem_reProdIm.1 hξ
    simp only [g]; rw [indicator_of_mem this.1, indicator_of_mem this.2, one_mul]
  have hg0 : ∀ ξ, ξ ∉ S ×ℂ Ioo 0 1 → g ξ = 0 := fun ξ hξ => by
    rw [Complex.mem_reProdIm, not_and_or] at hξ
    simp only [g]
    rcases hξ with h' | h'
    · rw [indicator_of_notMem h', zero_mul]
    · rw [indicator_of_notMem h', mul_zero]
  have hgk : ∀ ξ x, ξ ∈ S ×ℂ Ioo 0 1 → k ξ x = K (x - pp u ξ.re) := fun ξ x hξ => by
    have h' := Complex.mem_reProdIm.1 hξ
    have h1 : θ ξ.re = 1 := θ.one_of_mem_closedBall (by
      show _ ≤ π / 2 - c
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [h'.1.1, h'.1.2])
    have h2 : ζ ξ.im = 1 := ζ.one_of_mem_closedBall (by
      show _ ≤ (1 : ℝ)
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [h'.2.1, h'.2.2])
    simp only [k]; rw [h1, h2, one_mul, one_mul]
  have hSc : IsCompact (Icc c (π - c) ×ℂ Icc (0 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  have hSm : MeasurableSet (S ×ℂ Ioo (0 : ℝ) 1) := (Complex.measurable_re measurableSet_Ioo).inter (Complex.measurable_im measurableSet_Ioo)
  have hgi : ∀ m : ℕ, Integrable fun ξ => (1 + ‖ξ‖) ^ m * g ξ := fun m => by
    have h1 : IntegrableOn (fun ξ : ℂ => (1 + ‖ξ‖) ^ m) (S ×ℂ Ioo (0 : ℝ) 1) :=
      ((show Continuous fun ξ : ℂ => (1 + ‖ξ‖) ^ m by fun_prop).continuousOn.integrableOn_compact hSc).mono_set
        (Complex.reProdIm_subset_iff'.2 (Or.inl ⟨Ioo_subset_Icc_self, Ioo_subset_Icc_self⟩))
    refine ((integrable_indicator_iff hSm).2 h1).congr (ae_of_all _ fun ξ => ?_)
    by_cases hξ : ξ ∈ S ×ℂ Ioo (0 : ℝ) 1
    · simp only; rw [indicator_of_mem hξ, hgS ξ hξ, mul_one]
    · simp only; rw [indicator_of_notMem hξ, hg0 ξ hξ, mul_zero]
  have hval : ∀ z : ℂ, (∫ ξ, g ξ * k ξ z) = ∫ a in S, K (z - pp u a) := fun z => by
    rw [← slab (fun a => K (z - pp u a)) S measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    by_cases hξ : ξ ∈ S ×ℂ Ioo (0 : ℝ) 1
    · simp only; rw [hgk ξ z hξ]
    · have := hg0 ξ hξ
      simp only [g] at this ⊢; rw [this, zero_mul, zero_mul]
  have hsm := InteractingSLE.Sobolev.contDiff_integral_kernel hk hbd hgi
  have hz0 : ∀ z, z ∉ S06O2.rect (|u| + ρ) e → (∫ ξ, g ξ * k ξ z) = 0 := fun z hz =>
    integral_eq_zero_of_ae (ae_of_all _ fun ξ => by simp only; rw [hkz ξ z hz, mul_zero]; rfl)
  let Φ : Test quantumStrip := TestFunction.ofSupportedIn (S06O2.rect_sub he0)
    (ContDiffMapSupportedIn.of_support_subset hsm fun x hx => by_contra fun h' => hx (hz0 x h'))
  have hΦ : ∀ z, Φ z = ∫ ξ, g ξ * k ξ z := fun z => rfl
  have hin : ∀ ξ ∈ S ×ℂ Ioo (0 : ℝ) 1, φ ξ.re =
      TestFunction.ofSupportedIn (S06O2.rect_sub he0) (InteractingSLE.Sobolev.kernelIn hk hkz ξ) := fun ξ hξ =>
    S06O2.test_ext fun z => (hφ _ (Complex.mem_reProdIm.1 hξ).1 z).trans (hgk ξ z hξ).symm
  refine ⟨Φ, fun z => (hΦ z).trans (hval z), ?_, ?_⟩
  · rw [InteractingSLE.Sobolev.apply_integral_kernel h (S06O2.rect_sub he0) hk hkz hbd hgi Φ hΦ,
      ← slab (fun a => h (φ a)) S measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    by_cases hξ : ξ ∈ S ×ℂ Ioo (0 : ℝ) 1
    · simp only; rw [hin ξ hξ]
    · have := hg0 ξ hξ
      simp only [g] at this ⊢; rw [this, zero_mul, zero_mul]
  · let T : ℂ → ℝ := fun ξ => h (TestFunction.ofSupportedIn (S06O2.rect_sub he0) (InteractingSLE.Sobolev.kernelIn hk hkz ξ))
    have hT : Continuous T := (InteractingSLE.Sobolev.restrictIn h (S06O2.rect_sub he0)).continuous.comp
      (InteractingSLE.Sobolev.continuous_kernelIn hk hkz)
    have hcont : Continuous fun a : ℝ => T ((a : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) := hT.comp (by fun_prop)
    refine hcont.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    have hξ : ((a : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) ∈ S ×ℂ Ioo (0 : ℝ) 1 := by
      rw [Complex.mem_reProdIm]
      constructor
      · show ((a : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I).re ∈ Ioo c (π - c)
        simpa using ha
      · constructor <;> simp <;> norm_num
    show h _ = h _
    rw [← hin _ hξ]
    simp

end CriticalFK.P110
