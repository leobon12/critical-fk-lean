import CriticalFK.P1167Plan
import CriticalFK.P1224Model
import CriticalFK.P1224Mobius
import CriticalFK.P1224Read

/-! P1224: the thin bound in the canonical half-plane chart fixes the sleeve limit in every
other chart of the same disk. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped ContDiff
namespace CriticalFK.P1224
open S10 P205 P38 P1167

theorem exists_angular_small : ∃ ψ : ℝ → ℝ, AngularTest ψ ∧ (∫ t, ψ t) ≠ 0 ∧
    ∀ t, ψ t ≠ 0 → |t| ≤ Real.pi / 2 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hs : ∀ t ∈ tsupport (b.normed volume), |t| ≤ 1 := fun t ht => by
    rw [b.tsupport_normed_eq] at ht
    simpa using ht
  refine ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed, fun t ht => ?_⟩, ?_,
    fun t ht => ?_⟩
  · have := abs_le.1 (hs t ht)
    constructor <;> linarith [this.1, this.2, Real.pi_gt_three]
  · rw [b.integral_normed]; exact one_ne_zero
  · have := hs t (subset_tsupport _ ht)
    linarith [Real.pi_gt_three]

/-- The pulled sleeves are thin tests with mixed derivative `O(w ^ (-2))`. -/
theorem thin_sleeve {ζ : ℂ} (hζ : 0 < ζ.im) {ψ : ℝ → ℝ} (hψ : AngularTest ψ)
    (hs : ∀ t, ψ t ≠ 0 → |t| ≤ Real.pi / 2) :
    ∃ (N : ℕ) (C : ℝ), ∀ᶠ n in atTop, ∀ χ : Test hWin,
      (∀ z ∈ points hWin, χ z = sleeveDensity n ψ (mu ζ z) * ‖deriv (mu ζ) z‖ ^ 2) →
      (∀ z, χ z ≠ 0 → |z.re| ≤ N ∧ z.im ≤ N * sleeveWidth n) ∧
      ∀ z, |mixed χ z| ≤ C * (sleeveWidth n ^ 2)⁻¹ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (|ζ.re| + 4 * ζ.im)
  have hre0 := abs_nonneg ζ.re
  let Ω : Set ℂ := {z | z ≠ ζ ∧ z ≠ star ζ}
  let K : Set ℂ := {z | |z.re| ≤ N ∧ 0 ≤ z.im ∧ z.im ≤ ζ.im / 2}
  have hΩ : IsOpen Ω := isOpen_ne.inter isOpen_ne
  have hK : IsCompact K := by
    refine (isCompact_Icc.reProdIm isCompact_Icc : IsCompact
      (Icc (-(N : ℝ)) N ×ℂ Icc 0 (ζ.im / 2))).of_isClosed_subset ?_ fun z hz => ?_
    · exact (isClosed_le Complex.continuous_re.abs continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const))
    · exact ⟨abs_le.1 hz.1, hz.2⟩
  have hKΩ : K ⊆ Ω := by
    rintro z ⟨-, h0, h1⟩
    constructor
    · rintro rfl; linarith
    · rintro rfl; simp at h0; linarith
  obtain ⟨C, -, hC⟩ := mixed_bound hΩ hK hKΩ (body_smooth hψ) (N : ℝ)
  refine ⟨N, C, ?_⟩
  filter_upwards [width_tendsto.eventually_lt_const (show (0 : ℝ) < 1 / 8 by norm_num)]
    with n hn χ hχ
  have hw := width_pos n
  have hsupp : ∀ z, χ z ≠ 0 → z ∈ points hWin := fun z hz =>
    χ.tsupport_subset (subset_tsupport _ hz)
  have hbox : ∀ z, χ z ≠ 0 → 0 < z.im ∧ |z.re| ≤ N ∧ z.im ≤ 4 * ζ.im * sleeveWidth n := by
    intro z hz
    have hz' : 0 < z.im := hsupp z hz
    rw [hχ z (hsupp z hz)] at hz
    have := density_box hζ hz' hs (left_ne_zero_of_mul hz)
    exact ⟨hz', by linarith [this.1], this.2⟩
  have h4 : 4 * ζ.im * sleeveWidth n ≤ N * sleeveWidth n :=
    mul_le_mul_of_nonneg_right (by linarith) hw.le
  refine ⟨fun z hz => ⟨(hbox z hz).2.1, (hbox z hz).2.2.trans h4⟩, ?_⟩
  refine hC (sleeveWidth n) hw (by linarith) χ (fun z hz => ?_) ?_
  · by_cases hi : 0 < z.im
    · rw [hχ z hi, density_body hζ hz.2]
    · rw [body_low hζ ψ (mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hw).le (not_lt.1 hi)), mul_zero]
      by_contra h
      exact hi (hsupp z h)
  · refine closure_minimal (fun z hz => ?_) ?_
    · obtain ⟨h1, h2, h3⟩ := hbox z hz
      exact ⟨⟨h2, h1.le, by nlinarith⟩, h1.le, h3.trans h4⟩
    · exact hK.isClosed.inter ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const))

theorem Gap2_of : CriticalFK.P1167.Gap2 := by
  intro U hU z hz f hf h c hk
  have hb := boundaryChart_disk hU hz
  obtain ⟨hcd, hcb⟩ := coord_conformal hf
  obtain ⟨θ, ζ, hζ, hm⟩ := normal_form (m := fun u => coord f (boundaryChart U z u))
    (hcd.comp hb.1 hb.2.mapsTo) (hcb.comp hb.2)
  obtain ⟨ψ, hψ, hψ0, hψs⟩ := exists_angular_small
  refine ⟨θ, ψ, hψ, hψ0, ?_⟩
  obtain ⟨N, C, hNC⟩ := thin_sleeve hζ hψ hψs
  obtain ⟨y, hy, hb'⟩ := hk N
  have hlim : Tendsto (fun n => h (transportedSleeve ⊤ f θ n ψ) - c * ∫ t, ψ t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hy.const_mul C)
    filter_upwards [hNC, read_sleeve hf hb h c θ hψ] with n hn hr
    obtain ⟨χ, hχ, he⟩ := hr
    have hχ' : ∀ u ∈ points hWin, χ u = sleeveDensity n ψ (mu ζ u) * ‖deriv (mu ζ) u‖ ^ 2 := by
      intro u hu
      have hev : (fun v => cis (-θ) * coord f (boundaryChart U z v)) =ᶠ[𝓝 u] mu ζ := by
        filter_upwards [hWin.isOpen.mem_nhds hu] with v hv using hm v hv
      rw [hχ u hu, hev.deriv_eq, hm u hu]
      rfl
    obtain ⟨h1, h2⟩ := hn χ hχ'
    have h3 := hb' n χ h1 _ h2
    rw [mul_assoc C, inv_mul_cancel₀ (pow_ne_zero 2 (width_pos n).ne'), mul_one] at h3
    rw [he, add_sub_cancel_right]
    exact h3
  simpa using hlim.add_const (c * ∫ t, ψ t)

#print axioms Gap2_of

end CriticalFK.P1224
