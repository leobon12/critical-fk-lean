import IGBlueprint.Lib.Koebe
import IGBlueprint.Lib.N4_5U
import IGBlueprint.Geometry

/-! P434, part 11: univalent maps of large half-disks which are real on the real line, fix `0` and keep the size of one point of modulus `1`
are close to the identity; convergence of charts. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace CriticalFK.P434

open IGBlueprint IGBlueprint.Lib

/-- A normalized univalent function on the unit disc is `z + O(z²)`. -/
theorem exists_quad : ∃ C : ℝ, 0 < C ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → InjOn g (ball 0 1) → g 0 = 0 → deriv g 0 = 1 →
    ∀ z : ℂ, ‖z‖ < 1 / 2 → ‖g z - z‖ ≤ C * ‖z‖ ^ 2 := by
  set B : ℝ := (1 - 1 / 2 : ℝ) ^ (-QuantumZipper.CA.Koebe.koebeDistExp) with hB
  have hB0 : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨2 * (B + 2), by positivity, fun g hd hi h0 h1 z hz => ?_⟩
  have hsub : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hb : ∀ w ∈ ball (0 : ℂ) (1 / 2), ‖dslope g 0 w‖ ≤ B + 1 := fun w hw => by
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [Koebe.phi_zero h1, norm_one]; linarith
    · have hgr := QuantumZipper.CA.Koebe.norm_sub_le_growth_global hd hi (hsub hw)
      rw [h0, sub_zero, h1, norm_one, one_mul, Koebe.eq_mul_dslope h0 w, norm_mul, dist_zero_right] at hgr
      have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      rw [div_one] at hgr
      have hw' : ‖w‖ < 1 / 2 := mem_ball_zero_iff.1 hw
      have h2 : (1 - ‖w‖) ^ (-QuantumZipper.CA.Koebe.koebeDistExp) ≤ B :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (neg_nonpos.2 QuantumZipper.CA.Koebe.koebeDistExp_pos.le)
      have h3 : ‖w‖ * ‖dslope g 0 w‖ ≤ ‖w‖ * B := hgr.trans (by gcongr)
      linarith [le_of_mul_le_mul_left h3 hpos]
  have hdd : DifferentiableOn ℂ (dslope g 0) (ball 0 (1 / 2)) := (Koebe.differentiableOn_phi hd).mono hsub
  have hm : MapsTo (dslope g 0) (ball 0 (1 / 2)) (ball (dslope g 0 0) (B + 2 + 1)) := fun w hw => by
    rw [mem_ball, dist_eq_norm, Koebe.phi_zero h1]
    have := norm_sub_le (dslope g 0 w) 1
    rw [norm_one] at this
    linarith [hb w hw]
  have hm' : MapsTo (dslope g 0) (ball 0 (1 / 2)) (closedBall (dslope g 0 0) (B + 2)) := fun w hw => by
    rw [mem_closedBall, dist_eq_norm, Koebe.phi_zero h1]
    have := norm_sub_le (dslope g 0 w) 1
    rw [norm_one] at this
    linarith [hb w hw]
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdd hm' (mem_ball_zero_iff.2 hz)
  rw [dist_eq_norm, Koebe.phi_zero h1, dist_zero_right] at hs
  have e : g z - z = z * (dslope g 0 z - 1) := by rw [mul_sub, mul_one, ← Koebe.eq_mul_dslope h0 z]
  rw [e, norm_mul]
  calc ‖z‖ * ‖dslope g 0 z - 1‖ ≤ ‖z‖ * ((B + 2) / (1 / 2) * ‖z‖) := by gcongr
    _ = 2 * (B + 2) * ‖z‖ ^ 2 := by ring

/-- **Close to the identity.** -/
theorem near_id {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) : ∃ ρ : ℝ, 1 < ρ ∧ R ≤ ρ ∧ ∀ k : ℂ → ℂ, DifferentiableOn ℂ k (ball 0 ρ) → InjOn k (ball 0 ρ) →
    k 0 = 0 → (∃ l : ℝ, 0 < l ∧ deriv k 0 = l) → (∃ w : ℂ, ‖w‖ = 1 ∧ ‖k w‖ = 1) → ∀ w ∈ ball (0 : ℂ) R, ‖k w - w‖ ≤ ε := by
  obtain ⟨C, hC, hq⟩ := exists_quad
  refine ⟨3 + 2 * R + 2 * C + 2 * C * (R ^ 2 + R) / ε, by have : 0 ≤ 2 * C * (R ^ 2 + R) / ε := by positivity
                                                          linarith, by have : 0 ≤ 2 * C * (R ^ 2 + R) / ε := by positivity
                                                                       linarith, fun k hd hi h0 ⟨l, hl, hl'⟩ ⟨w₀, hw₀, hk₀⟩ w hw => ?_⟩
  set ρ : ℝ := 3 + 2 * R + 2 * C + 2 * C * (R ^ 2 + R) / ε with hρ
  have hx : 0 ≤ 2 * C * (R ^ 2 + R) / ε := by positivity
  have hρ0 : 0 < ρ := by linarith
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hmap : MapsTo (fun z : ℂ => (ρ : ℂ) * z) (ball 0 1) (ball 0 ρ) := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    have := mem_ball_zero_iff.1 hz
    calc ρ * ‖z‖ < ρ * 1 := by gcongr
      _ = ρ := mul_one _
  set g : ℂ → ℂ := fun z => k (ρ * z) / (ρ * l) with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) := (hd.comp (by fun_prop) hmap).div_const _
  have hgi : InjOn g (ball 0 1) := fun x hx y hy h => by
    have h1 : k (ρ * x) = k (ρ * y) := (div_left_inj' (mul_ne_zero hρc hlc)).1 h
    exact mul_left_cancel₀ hρc (hi (hmap hx) (hmap hy) h1)
  have hg0 : g 0 = 0 := by simp [hg, h0]
  have hg1 : deriv g 0 = 1 := by
    have h1 : HasDerivAt k (l : ℂ) ((ρ : ℂ) * 0) := by
      rw [mul_zero, ← hl']; exact (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ0))).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => (ρ : ℂ) * z) (ρ : ℂ) 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (ρ : ℂ)
    have h3 : HasDerivAt g ((l : ℂ) * ρ / (ρ * l)) 0 := (HasDerivAt.comp (0 : ℂ) h1 h2).div_const _
    rw [h3.deriv, mul_comm (ρ : ℂ), div_self (mul_ne_zero hlc hρc)]
  have key : ∀ z : ℂ, 2 * ‖z‖ < ρ → ‖k z - l * z‖ ≤ C * l * ‖z‖ ^ 2 / ρ := fun z hz => by
    have h1 := hq g hgd hgi hg0 hg1 (z / ρ) (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le, div_lt_iff₀ hρ0]; linarith)
    have e : k z - l * z = (ρ * l) * (g (z / ρ) - z / ρ) := by
      simp only [hg]
      rw [mul_div_cancel₀ z hρc]
      field_simp
    rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hρ0.le, Real.norm_of_nonneg hl.le]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le] at h1
    calc ρ * l * ‖g (z / ρ) - z / ρ‖ ≤ ρ * l * (C * (‖z‖ / ρ) ^ 2) := by gcongr
      _ = C * l * ‖z‖ ^ 2 / ρ := by field_simp
  have h1 := key w₀ (by rw [hw₀]; linarith)
  rw [hw₀, one_pow, mul_one] at h1
  have h2 : |1 - l| ≤ C * l / ρ := by
    refine le_trans ?_ h1
    have := abs_norm_sub_norm_le (k w₀) (l * w₀)
    rwa [hk₀, norm_mul, hw₀, mul_one, Complex.norm_real, Real.norm_of_nonneg hl.le] at this
  have h3 : C / ρ ≤ 1 / 2 := by rw [div_le_iff₀ hρ0]; linarith
  have h4 : l ≤ 2 := by
    have h5 : C * l / ρ = C / ρ * l := by ring
    have h6 : C / ρ * l ≤ 1 / 2 * l := by gcongr
    have := (abs_le.1 h2).1
    linarith
  have h5 : |1 - l| ≤ 2 * C / ρ := h2.trans (by gcongr ?_ / _; nlinarith)
  have hwR : ‖w‖ < R := mem_ball_zero_iff.1 hw
  have h6 := key w (by linarith)
  have e : k w - w = (k w - l * w) - ((1 - l : ℝ) : ℂ) * w := by push_cast; ring
  rw [e]
  calc ‖(k w - l * w) - ((1 - l : ℝ) : ℂ) * w‖ ≤ ‖k w - l * w‖ + ‖((1 - l : ℝ) : ℂ) * w‖ := norm_sub_le _ _
    _ ≤ C * l * ‖w‖ ^ 2 / ρ + |1 - l| * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
    _ ≤ C * 2 * R ^ 2 / ρ + 2 * C / ρ * R := by gcongr
    _ = 2 * C * (R ^ 2 + R) / ρ := by ring
    _ ≤ ε := by
        rw [div_le_iff₀ hρ0]
        have : 2 * C * (R ^ 2 + R) = ε * (2 * C * (R ^ 2 + R) / ε) := by field_simp
        rw [this]
        gcongr
        linarith

/-- **Convergence from maps close to the identity.** -/
theorem tendsto_of_near {F : ℂ → ℂ} {G : ℕ → ℂ → ℂ} (hF : ContinuousOn F H)
    (h : ∀ R > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball 0 R) ∧ InjOn k (ball 0 R) ∧
      (∀ w ∈ ball (0 : ℂ) R, ‖k w - w‖ ≤ ε) ∧ ∀ w ∈ H ∩ ball 0 R, G n (k w) = F w) :
    TendstoLocallyUniformlyOn G F atTop H := by
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro e he v hv
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.isOpen_iff.1 hHo v hv
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.1 (hF.continuousAt (hHo.mem_nhds hv)) (e / 2) (half_pos he)
  set δ := min δ₁ δ₂ with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨ball v (δ / 4), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds v (by positivity)), ?_⟩
  filter_upwards [h (‖v‖ + δ) (by positivity) (δ / 16) (by positivity)] with n ⟨k, kd, ki, kn, kG⟩ y hy
  have hyv : dist y v < δ / 4 := hy
  have hcl : closedBall y (δ / 2) ⊆ ball v δ := fun z hz => by
    have := dist_triangle z y v
    have hz' : dist z y ≤ δ / 2 := hz
    show dist z v < δ
    linarith
  have hbR : ball v δ ⊆ ball 0 (‖v‖ + δ) := fun z hz => by
    have := norm_sub_norm_le z v
    have hz' : dist z v < δ := hz
    rw [dist_eq_norm] at hz'
    rw [mem_ball_zero_iff]; linarith
  have hyb : y ∈ closedBall y (δ / 2) := mem_closedBall_self (by positivity)
  have hdc : DiffContOnCl ℂ k (ball y (δ / 2)) := by
    refine ⟨kd.mono (ball_subset_closedBall.trans (hcl.trans hbR)), ?_⟩
    rw [closure_ball y (by positivity)]
    exact kd.continuousOn.mono (hcl.trans hbR)
  have hsph : ∀ z ∈ sphere y (δ / 2), 3 * δ / 8 ≤ ‖k z - k y‖ := fun z hz => by
    have a1 := kn z (hbR (hcl (sphere_subset_closedBall hz)))
    have a2 := kn y (hbR (hcl hyb))
    have a3 : ‖z - y‖ = δ / 2 := by rw [← dist_eq_norm]; exact hz
    have e' : z - y = (k z - k y) - (k z - z) + (k y - y) := by ring
    have a4 := norm_add_le ((k z - k y) - (k z - z)) (k y - y)
    have a5 := norm_sub_le (k z - k y) (k z - z)
    rw [← e', a3] at a4
    linarith
  have hfr : ∃ᶠ z in 𝓝 y, k z ≠ k y := by
    have a1 : ∃ᶠ z in 𝓝 y, z ≠ y := by
      have : ∃ᶠ z in 𝓝[≠] y, z ≠ y := (eventually_mem_nhdsWithin : ∀ᶠ z in 𝓝[≠] y, z ∈ ({y}ᶜ : Set ℂ)).frequently
      exact this.filter_mono nhdsWithin_le_nhds
    refine (a1.and_eventually (closedBall_mem_nhds y (show 0 < δ / 2 by positivity))).mono fun z hz h' => hz.1 ?_
    exact ki (hbR (hcl hz.2)) (hbR (hcl hyb)) h'
  have hsub := hdc.ball_subset_image_closedBall (by positivity) hsph hfr
  obtain ⟨z, hz, hkz⟩ := hsub (show y ∈ ball (k y) (3 * δ / 8 / 2) by
    have := kn y (hbR (hcl hyb))
    rw [mem_ball, dist_comm, dist_eq_norm]; linarith)
  have hzv := hcl hz
  have hzH : z ∈ H := h1 (ball_subset_ball (min_le_left _ _) hzv)
  have a1 := kG z ⟨hzH, hbR hzv⟩
  rw [hkz] at a1
  rw [a1]
  have b1 := h2 (show dist y v < δ₂ from hyv.trans_le (by linarith [min_le_right δ₁ δ₂]))
  have b2 := h2 (show dist z v < δ₂ from lt_of_lt_of_le hzv (min_le_right _ _))
  have := dist_triangle_right (F y) (F z) (F v)
  linarith

/-- **The reflected transition map.** -/
theorem reflected {k : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ k (H ∩ ball 0 ρ)) (hi : InjOn k (H ∩ ball 0 ρ)) (hm : MapsTo k (H ∩ ball 0 ρ) H)
    (hc : ContinuousOn k (QuantumZipper.Hbar ∩ ball 0 ρ)) (hr : ∀ z ∈ ball (0 : ℂ) ρ, z.im = 0 → (k z).im = 0) (h0 : k 0 = 0) :
    ∃ K : ℂ → ℂ, DifferentiableOn ℂ K (ball 0 ρ) ∧ InjOn K (ball 0 ρ) ∧ EqOn K k (QuantumZipper.Hbar ∩ ball 0 ρ) ∧
      ∃ l : ℝ, 0 < l ∧ deriv K 0 = l := by
  obtain ⟨K, Kd, Ki, Ke⟩ := N4_5U.exists_univalent_reflection hd hi hm hc hr
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have h0' : K 0 = 0 := (Ke ⟨le_refl (0 : ℝ), hb0⟩).trans h0
  have hD : HasDerivAt K (deriv K 0) 0 := (Kd.differentiableAt (isOpen_ball.mem_nhds hb0)).hasDerivAt
  have hne : deriv K 0 ≠ 0 := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball Kd Ki hb0
  set c := deriv K 0 with hcdef
  have hlim := hasDerivAt_iff_tendsto_slope_zero.1 hD
  have hlim' : Tendsto (fun t : ℂ => t⁻¹ * K t) (𝓝[≠] 0) (𝓝 c) := by
    refine hlim.congr fun t => ?_
    rw [zero_add, h0', sub_zero, smul_eq_mul]
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < ρ :=
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ))
  have way : ∀ u : ℂ, u ≠ 0 → Tendsto (fun t : ℝ => (u * t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := fun u hu => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun t : ℝ => (u * t : ℂ)) (𝓝 0) (𝓝 (u * ((0 : ℝ) : ℂ))) :=
        (continuous_const.mul Complex.continuous_ofReal).tendsto 0
      rw [Complex.ofReal_zero, mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [hpos] with t ht
      exact mul_ne_zero hu (by exact_mod_cast ht.1.ne')
  -- along the negative line
  have l1 := hlim'.comp (way (-1) (by norm_num))
  have hreal : ∀ᶠ t : ℝ in 𝓝[>] 0, ((((-1 : ℂ) * t)⁻¹ * K (-1 * t))).im = 0 := by
    filter_upwards [hpos] with t ht
    have e : (-1 : ℂ) * t = ((-t : ℝ) : ℂ) := by push_cast; ring
    have hb : ((-t : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht.1]; exact ht.2
    have h1 : (K ((-t : ℝ) : ℂ)).im = 0 := by
      rw [Ke ⟨le_of_eq (Complex.ofReal_im _).symm, hb⟩]; exact hr _ hb (Complex.ofReal_im _)
    rw [e, ← Complex.ofReal_inv, Complex.im_ofReal_mul, h1, mul_zero]
  have him : c.im = 0 := by
    have h1 := (Complex.continuous_im.tendsto c).comp l1
    exact tendsto_nhds_unique_of_eventuallyEq h1 tendsto_const_nhds (hreal.mono fun t ht => ht)
  -- along the imaginary line
  have l2 := hlim'.comp (way Complex.I Complex.I_ne_zero)
  have hre : 0 ≤ c.re := by
    have h1 := (Complex.continuous_re.tendsto c).comp l2
    refine ge_of_tendsto h1 ?_
    filter_upwards [hpos] with t ht
    have hz : Complex.I * (t : ℂ) ∈ H ∩ ball 0 ρ := by
      constructor
      · show 0 < (Complex.I * (t : ℂ)).im
        simpa using ht.1
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
    have h2 : 0 < (K (Complex.I * t)).im := by
      rw [Ke ⟨le_of_lt (show 0 < (Complex.I * (t : ℂ)).im from hz.1), hz.2⟩]; exact hm hz
    show 0 ≤ ((Complex.I * (t : ℂ))⁻¹ * K (Complex.I * t)).re
    have e : (Complex.I * (t : ℂ))⁻¹ * K (Complex.I * t) = ((t⁻¹ : ℝ) : ℂ) * (-Complex.I * K (Complex.I * t)) := by
      rw [mul_inv, Complex.inv_I]; push_cast; ring
    rw [e, Complex.re_ofReal_mul]
    have : (-Complex.I * K (Complex.I * t)).re = (K (Complex.I * t)).im := by simp [Complex.mul_re]
    rw [this]
    exact mul_nonneg (inv_nonneg.2 ht.1.le) h2.le
  have hcr : c = (c.re : ℂ) := Complex.ext (by simp) (by simp [him])
  have hpos' : 0 < c.re := lt_of_le_of_ne hre fun h => hne (by rw [hcr, ← h, Complex.ofReal_zero])
  exact ⟨K, Kd, Ki, Ke, c.re, hpos', hcr⟩

end CriticalFK.P434
