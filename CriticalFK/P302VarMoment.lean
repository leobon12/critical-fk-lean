import InteractingSLE.SLE8.SpaceFilling.Moment

/-!
# P302: a moment of `f̂_t'(iy)` at `κ = 4`, summed over all mesh times and scales

`E[(y|f̂_t'(iy)|)^{15/8} |f̂_t(iy)|^{3/8}] ≤ y^{9/4}` (Rohde–Schramm supermartingale at `r = 3/4`), and `4^m` mesh times at
height `y = 2^{1-m}` leave the summable factor `2^{-m/4}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology QuantumZipper QuantumZipper.RS
open scoped NNReal ENNReal

namespace CriticalFK.P302

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem moment_rev {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {T : ℝ} (hT : 0 ≤ T) {y : ℝ} (hy : 0 < y) :
    ∫⁻ ω, ENNReal.ofReal (‖deriv (revMap (drive 4 B ω) T) (y * Complex.I)‖ ^ (15 / 8 : ℝ) *
      ‖revMap (drive 4 B ω) T (y * Complex.I)‖ ^ (3 / 8 : ℝ)) ∂P ≤ ENNReal.ofReal (y ^ (3 / 8 : ℝ)) := by
  have hz : (y : ℂ) * Complex.I ∈ H := by
    show 0 < ((y : ℂ) * Complex.I).im
    simpa using hy
  have h := rs_martingale_bound hB (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) ≤ 3 / 4) hT hz
  have e1 : rsLam 4 (3 / 4) = 15 / 8 := by unfold rsLam; norm_num
  have e2 : rsZeta 4 (3 / 4) = 3 / 8 := by unfold rsZeta; norm_num
  have him : ((y : ℂ) * Complex.I).im = y := by simp
  have hn : ‖(y : ℂ) * Complex.I‖ = y := by simp [abs_of_pos hy]
  rw [e1, e2, him, hn, div_self hy.ne', Real.one_rpow, mul_one] at h
  refine le_trans (lintegral_mono_ae ?_) h
  filter_upwards [hB.cont] with ω hc
  refine ENNReal.ofReal_le_ofReal ?_
  set Z := revMap (drive 4 B ω) T (y * Complex.I) with hZ
  have hY : 0 < Z.im := TwoPoint.im_revMap_pos (drive_continuous hc) hz hT
  have hYZ : Z.im ≤ ‖Z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm Z)
  have hZ0 : 0 < ‖Z‖ := hY.trans_le hYZ
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e3 : Z.im ^ (3 / 8 : ℝ) * (Z.im / ‖Z‖) ^ (-2 * (3 / 4) : ℝ) = Z.im ^ (-(9 / 8) : ℝ) * ‖Z‖ ^ (3 / 2 : ℝ) := by
    have e4 : ‖Z‖ ^ (3 / 2 : ℝ) = (‖Z‖ ^ (-2 * (3 / 4) : ℝ))⁻¹ := by rw [← Real.rpow_neg hZ0.le]; norm_num
    rw [Real.div_rpow hY.le hZ0.le, e4, ← div_eq_mul_inv, ← mul_div_assoc, ← Real.rpow_add hY]
    norm_num
  rw [e3]
  calc ‖Z‖ ^ (3 / 8 : ℝ) = ‖Z‖ ^ (-(9 / 8) : ℝ) * ‖Z‖ ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hZ0]; norm_num
    _ ≤ Z.im ^ (-(9 / 8) : ℝ) * ‖Z‖ ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hY hYZ (by norm_num)) (by positivity)

/-- The weight of a time and a height. -/
def wgt (W : ℝ → ℝ) (t y : ℝ) : ℝ :=
  (y * ‖deriv (fwdMapInv W t) (y * Complex.I)‖) ^ (15 / 8 : ℝ) * ‖fwdMapInv W t (y * Complex.I)‖ ^ (3 / 8 : ℝ)

theorem wgt_nonneg (W : ℝ → ℝ) (t : ℝ) {y : ℝ} (hy : 0 < y) : 0 ≤ wgt W t y := by unfold wgt; positivity

section Good

variable {B : ℝ≥0 → Ω → ℝ}

theorem measurable_wgt (hBm : ∀ s, Measurable (B s)) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0)
    {t : ℝ} (ht : 0 ≤ t) {y : ℝ} (hy : 0 < y) : Measurable fun ω => wgt (drive 4 B ω) t y := by
  have hz : (y : ℂ) * Complex.I ∈ H := by
    show 0 < ((y : ℂ) * Complex.I).im
    simpa using hy
  obtain ⟨h1, h2⟩ := InteractingSLE.SLE8.SpaceFilling.measurable_fwdMapInv_deriv_drive hBm hBc hB0 4 ht hz
  exact ((h2.const_mul y).pow_const _).mul (h1.norm.pow_const _)

theorem lintegral_wgt (hB : IsBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0)
    {t : ℝ} (ht : 0 ≤ t) {y : ℝ} (hy : 0 < y) :
    ∫⁻ ω, ENNReal.ofReal (wgt (drive 4 B ω) t y) ∂P ≤ ENNReal.ofReal (y ^ (9 / 4 : ℝ)) := by
  have hz : (y : ℂ) * Complex.I ∈ H := by
    show 0 < ((y : ℂ) * Complex.I).im
    simpa using hy
  have hrev : IsBrownianReal (UnzipInvariance.revBM B t.toNNReal) P :=
    UnzipInvariance.isBrownianReal_revBM hB.toIsPreBrownianReal hBc t.toNNReal
  have h := moment_rev hrev ht hy
  calc ∫⁻ ω, ENNReal.ofReal (wgt (drive 4 B ω) t y) ∂P
      = ∫⁻ ω, ENNReal.ofReal (y ^ (15 / 8 : ℝ)) * ENNReal.ofReal (‖deriv (revMap (drive 4 (UnzipInvariance.revBM B t.toNNReal) ω) t) (y * Complex.I)‖ ^ (15 / 8 : ℝ) *
          ‖revMap (drive 4 (UnzipInvariance.revBM B t.toNNReal) ω) t (y * Complex.I)‖ ^ (3 / 8 : ℝ)) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [← ENNReal.ofReal_mul (by positivity), wgt, Real.mul_rpow hy.le (norm_nonneg _),
          deriv_fwdMapInv_eq_deriv_revMap_revBM 4 ht (hBc ω) (hB0 ω) hz,
          fwdMapInv_drive_eq_revMap_revBM 4 B ht (hBc ω) (hB0 ω) hz, mul_assoc]
    _ = ENNReal.ofReal (y ^ (15 / 8 : ℝ)) * ∫⁻ ω, _ ∂P := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (y ^ (15 / 8 : ℝ)) * ENNReal.ofReal (y ^ (3 / 8 : ℝ)) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hy]; norm_num

end Good

/-- The number of mesh times, the factor `2^{m/8}` and the moment together are summable. -/
theorem level_bound (N m : ℕ) : ((N * 4 ^ m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m / 8 : ℝ) * (2 * (1 / 2 : ℝ) ^ m) ^ (9 / 4 : ℝ)) ≤
    ((N + 1) * 2 ^ (9 / 4 : ℝ)) * ((2 : ℝ) ^ (-(1 / 8) : ℝ)) ^ m := by
  have h1 : ((N * 4 ^ m + 1 : ℕ) : ℝ) ≤ (N + 1) * (2 : ℝ) ^ (2 * (m : ℝ)) := by
    have h4 : (2 : ℝ) ^ (2 * (m : ℝ)) = 4 ^ m := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]; norm_num
    rw [h4]; push_cast
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := m)]
  have h2 : (2 * (1 / 2 : ℝ) ^ m) ^ (9 / 4 : ℝ) = 2 ^ (9 / 4 : ℝ) * (2 : ℝ) ^ (-(9 / 4) * (m : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
      ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  have h3 : ((2 : ℝ) ^ (-(1 / 8) : ℝ)) ^ m = 2 ^ (-(1 / 8) * (m : ℝ)) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [h2, h3]
  calc _ ≤ ((N + 1) * (2 : ℝ) ^ (2 * (m : ℝ))) * ((2 : ℝ) ^ (m / 8 : ℝ) * (2 ^ (9 / 4 : ℝ) * (2 : ℝ) ^ (-(9 / 4) * (m : ℝ)))) := by gcongr
    _ = ((N + 1) * 2 ^ (9 / 4 : ℝ)) * ((2 : ℝ) ^ (2 * (m : ℝ)) * (2 : ℝ) ^ (m / 8 : ℝ) * (2 : ℝ) ^ (-(9 / 4) * (m : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 2; ring

/-- **All weights together are finite**, almost surely. -/
theorem ae_sum_wgt {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (N : ℕ) :
    ∀ᵐ ω ∂P, ∃ X : ℝ, ∀ G : Finset (ℕ × ℕ), (∀ g ∈ G, g.2 ≤ N * 4 ^ g.1) →
      ∑ g ∈ G, (2 : ℝ) ^ (g.1 / 8 : ℝ) * wgt (drive 4 B ω) (g.2 * (1 / 4 : ℝ) ^ g.1) (2 * (1 / 2 : ℝ) ^ g.1) ≤ X := by
  obtain ⟨B'', hB''m, hB''c, hB''0, hB''br, hB''eq⟩ := exists_good_version0 hB
  set h : ℕ → ℕ → Ω → ℝ≥0∞ := fun m k ω =>
    ENNReal.ofReal ((2 : ℝ) ^ (m / 8 : ℝ) * wgt (drive 4 B'' ω) (k * (1 / 4 : ℝ) ^ m) (2 * (1 / 2 : ℝ) ^ m)) with hh
  have hm : ∀ m k, Measurable (h m k) := fun m k =>
    ((measurable_wgt hB''m hB''c hB''0 (by positivity) (by positivity)).const_mul _).ennreal_ofReal
  set Z : Ω → ℝ≥0∞ := fun ω => ∑' m, ∑ k ∈ Finset.range (N * 4 ^ m + 1), h m k ω with hZ
  have hZm : Measurable Z := Measurable.tsum fun m => Finset.measurable_sum _ fun k _ => hm m k
  have hZi : ∫⁻ ω, Z ω ∂P ≠ ⊤ := by
    have h1 : ∫⁻ ω, Z ω ∂P ≤ ∑' m : ℕ, ENNReal.ofReal (((N + 1) * 2 ^ (9 / 4 : ℝ)) * ((2 : ℝ) ^ (-(1 / 8) : ℝ)) ^ m) := by
      rw [lintegral_tsum fun m => (Finset.measurable_sum _ fun k _ => hm m k).aemeasurable]
      refine ENNReal.tsum_le_tsum fun m => ?_
      rw [lintegral_finsetSum _ fun k _ => hm m k]
      calc ∑ k ∈ Finset.range (N * 4 ^ m + 1), ∫⁻ ω, h m k ω ∂P
          ≤ ∑ _k ∈ Finset.range (N * 4 ^ m + 1), ENNReal.ofReal ((2 : ℝ) ^ (m / 8 : ℝ) * (2 * (1 / 2 : ℝ) ^ m) ^ (9 / 4 : ℝ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            simp only [hh]
            simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 ^ (m / 8 : ℝ) by positivity)]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr
            exact lintegral_wgt hB''br hB''c hB''0 (by positivity) (by positivity)
        _ = ENNReal.ofReal (((N * 4 ^ m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m / 8 : ℝ) * (2 * (1 / 2 : ℝ) ^ m) ^ (9 / 4 : ℝ))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ENNReal.ofReal_mul (p := ((N * 4 ^ m + 1 : ℕ) : ℝ)) (by positivity), ENNReal.ofReal_natCast]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (level_bound N m)
    refine ne_top_of_le_ne_top ?_ h1
    exact ((summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).mul_left _).tsum_ofReal_ne_top
  filter_upwards [ae_lt_top hZm hZi, hB''eq] with ω hω heq
  have hdr : drive 4 B ω = drive 4 B'' ω := funext fun s => by simp [drive, heq]
  refine ⟨(Z ω).toReal, fun G hG => ?_⟩
  rw [hdr]
  have hnn : ∀ g ∈ G, 0 ≤ (2 : ℝ) ^ (g.1 / 8 : ℝ) * wgt (drive 4 B'' ω) (g.2 * (1 / 4 : ℝ) ^ g.1) (2 * (1 / 2 : ℝ) ^ g.1) :=
    fun g _ => mul_nonneg (by positivity) (wgt_nonneg _ _ (by positivity))
  refine (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 ?_
  rw [ENNReal.ofReal_sum_of_nonneg hnn]
  classical
  set M := G.image Prod.fst with hM
  calc ∑ g ∈ G, h g.1 g.2 ω ≤ ∑ g ∈ M.sigma fun m => Finset.range (N * 4 ^ m + 1), h g.1 g.2 ω := by
        rw [← Finset.sum_image (s := G) (g := fun g : ℕ × ℕ => (⟨g.1, g.2⟩ : Σ _ : ℕ, ℕ)) (f := fun g => h g.1 g.2 ω)
          (fun a _ b _ hab => by simpa [Prod.ext_iff] using hab)]
        refine Finset.sum_le_sum_of_subset fun g hg => ?_
        obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg
        exact Finset.mem_sigma.2 ⟨Finset.mem_image_of_mem _ hg', Finset.mem_range.2 (Nat.lt_succ_of_le (hG g' hg'))⟩
    _ = ∑ m ∈ M, ∑ k ∈ Finset.range (N * 4 ^ m + 1), h m k ω := Finset.sum_sigma _ _ _
    _ ≤ Z ω := ENNReal.sum_le_tsum _

end CriticalFK.P302
