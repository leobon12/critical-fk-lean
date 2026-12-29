import CriticalFK.P11LocalRemoval
import CriticalFK.P1945Cell
import IGBlueprint.Lib.N9_5FinSob

/-! P1963, part 1: **a free field of the disk has no part at a point** (`npp_ae`): a distribution of regularity -1/8 sees nothing of a test which is
cut off at scale ε around a point, since the square integral of this test goes to zero and its energy is bounded. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real FourierTransform
namespace CriticalFK.P1963
open S11 P11

theorem weight_le {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 1 ≤ t) : t ^ (1 / 8 : ℝ) ≤ δ * t + (4 * δ)⁻¹ := by
  have h1 : t ^ (1 / 8 : ℝ) ≤ √t := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have h2 : √t ^ 2 = t := Real.sq_sqrt (by linarith)
  have h3 : 0 ≤ (2 * δ * √t - 1) ^ 2 := sq_nonneg _
  have h4 : √t ≤ δ * t + (4 * δ)⁻¹ := by
    rw [← sub_nonneg]
    have : δ * t + (4 * δ)⁻¹ - √t = (2 * δ * √t - 1) ^ 2 / (4 * δ) := by
      field_simp; nlinarith
    rw [this]; positivity
  exact h1.trans h4

/-- The norm of order 1/8 between energy and square integral. -/
theorem sob_split {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : PlaneTest,
    IGBlueprint.sobolevSq (1 / 8) φ ≤ δ * planeEnergy φ + C * ∫ z, φ z ^ 2 := by
  set D : ℝ := (2 * π) ^ 2 * (4 * π ^ 2) ^ (1 / 8 : ℝ) with hD
  have hD0 : 0 < D := by positivity
  set e : ℝ := δ / D
  have he : 0 < e := div_pos hδ hD0
  refine ⟨D * (4 * e)⁻¹, by positivity, fun φ => ?_⟩
  have hE : 0 ≤ planeEnergy φ := integral_nonneg fun _ => by positivity
  have hI : 0 ≤ ∫ z, φ z ^ 2 := integral_nonneg fun _ => sq_nonneg _
  let S := InteractingSLE.Sobolev.schwartzCplx φ.contDiff φ.hasCompactSupport
  have h0 : ∫⁻ ξ, ENNReal.ofReal (‖𝓕 (InteractingSLE.Sobolev.cplx φ) ξ‖ ^ 2) = ENNReal.ofReal (∫ z, φ z ^ 2) := by
    rw [InteractingSLE.Sobolev.fourier_cplx_eq φ.contDiff φ.hasCompactSupport]
    refine (Lib.N59_2Fin.lintegral_plancherel S).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (Lib.N59_2Fin.integrable_norm_sq S) (Eventually.of_forall fun z => sq_nonneg _)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show ‖((φ z : ℝ) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hc := InteractingSLE.Sobolev.continuous_fourier_cplx φ.contDiff φ.hasCompactSupport
  have h1 : InteractingSLE.Sobolev.sobolevSq (1 / 8) φ ≤ ENNReal.ofReal (e * planeEnergy φ + (4 * e)⁻¹ * ∫ z, φ z ^ 2) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul he.le, ENNReal.ofReal_mul (by positivity), ← h0]
    refine le_trans ?_ (add_le_add_left (mul_le_mul_right (fourier_energy_bound φ (s := 1) zero_le_one le_rfl) _) _)
    unfold InteractingSLE.Sobolev.sobolevSq
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_right]
    · refine lintegral_mono fun ξ => ?_
      rw [← ENNReal.ofReal_mul he.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
        (mul_nonneg he.le (mul_nonneg (sq_nonneg _) (InteractingSLE.Sobolev.sobWeight_pos 1 ξ).le)) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := weight_le he (t := 1 + ‖ξ‖ ^ 2) (by nlinarith [norm_nonneg ξ])
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖𝓕 (InteractingSLE.Sobolev.cplx φ) ξ‖)
      unfold InteractingSLE.Sobolev.sobWeight
      rw [Real.rpow_one]
      refine h3.trans (le_of_eq (by ring))
    · exact (ENNReal.measurable_ofReal.comp (hc.norm.pow 2).measurable).const_mul _
  have h2 : ENNReal.ofReal (Lib.N4_7.sobIG (1 / 8) φ) ≤ ENNReal.ofReal (D * (e * planeEnergy φ + (4 * e)⁻¹ * ∫ z, φ z ^ 2)) := by
    refine (Lib.N4_7.sobIG_le φ.contDiff φ.hasCompactSupport (by norm_num)).trans ?_
    rw [ENNReal.ofReal_mul hD0.le]
    gcongr
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  refine h3.trans (le_of_eq ?_)
  have : D * e = δ := by simp only [e]; field_simp
  linear_combination (planeEnergy φ) * this

/-- The scaled integral. -/
theorem int_scale (g : ℂ → ℝ) (z₀ : ℂ) {ε : ℝ} (hε : 0 < ε) : ∫ z, g ((ε⁻¹ : ℝ) • (z - z₀)) = ε ^ 2 * ∫ z, g z := by
  rw [integral_sub_right_eq_self (fun z => g ((ε⁻¹ : ℝ) • z)) z₀, Measure.integral_comp_inv_smul_of_nonneg _ _ hε.le,
    Complex.finrank_real_complex, smul_eq_mul]

/-- The derivative of the cut test. -/
theorem cut_deriv (φ : PlaneTest) {χ : ℂ → ℝ} (hχ : smooth χ) {z₀ : ℂ} {ε : ℝ} {T : PlaneTest}
    (hT : ∀ z, T z = χ ((ε⁻¹ : ℝ) • (z - z₀)) * φ z) {A B : ℝ} {z : ℂ} (hA : φ z ^ 2 ≤ A ^ 2) (hB : χ ((ε⁻¹ : ℝ) • (z - z₀)) ^ 2 ≤ B ^ 2) (v : ℂ) :
    (fderiv ℝ (fun w => T w) z v) ^ 2 ≤
      (ε⁻¹) ^ 2 * (2 * A ^ 2 * (fderiv ℝ χ ((ε⁻¹ : ℝ) • (z - z₀)) v) ^ 2) + 2 * B ^ 2 * (fderiv ℝ φ z v) ^ 2 := by
  have hd := hχ.differentiable (by simp)
  have hφd := φ.contDiff.differentiable (by simp)
  have e : (fun w => T w) = fun w => χ ((ε⁻¹ : ℝ) • (w - z₀)) * φ w := funext hT
  have d1 : HasFDerivAt (fun w : ℂ => (ε⁻¹ : ℝ) • (w - z₀)) ((ε⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) z :=
    ((hasFDerivAt_id z).sub_const z₀).fun_const_smul _
  have d2 := ((hd ((ε⁻¹ : ℝ) • (z - z₀))).hasFDerivAt.comp z d1).mul (hφd z).hasFDerivAt
  have d3 : fderiv ℝ (fun w => T w) z v = χ ((ε⁻¹ : ℝ) • (z - z₀)) * fderiv ℝ φ z v +
      φ z * (ε⁻¹ * fderiv ℝ χ ((ε⁻¹ : ℝ) • (z - z₀)) v) := by
    rw [e]
    refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (HasFDerivAt.fderiv d2)).trans ?_
    simp
  rw [d3]
  generalize χ ((ε⁻¹ : ℝ) • (z - z₀)) = a at *
  generalize fderiv ℝ χ ((ε⁻¹ : ℝ) • (z - z₀)) v = b
  generalize fderiv ℝ φ z v = c
  have h3 := mul_le_mul_of_nonneg_right hB (sq_nonneg c)
  have h4 := mul_le_mul_of_nonneg_right hA (sq_nonneg (ε⁻¹ * b))
  have h5 := sq_nonneg (a * c - φ z * (ε⁻¹ * b))
  nlinarith

theorem alg_low {A a p b c : ℝ} (h : p ^ 2 ≤ A ^ 2) : (a * p) ^ 2 ≤ A ^ 2 * a ^ 2 + 2 * A ^ 2 * (b ^ 2 + c ^ 2) := by
  have h1 := mul_le_mul_of_nonneg_right h (sq_nonneg a)
  have h2 : 0 ≤ 2 * A ^ 2 * (b ^ 2 + c ^ 2) := by positivity
  nlinarith

theorem alg_top {A B e x y z a b c d f : ℝ} (he : 1 ≤ e) (hx : x ≤ A ^ 2 * a ^ 2)
    (hy : y ≤ e * (2 * A ^ 2 * b ^ 2) + 2 * B ^ 2 * c ^ 2) (hz : z ≤ e * (2 * A ^ 2 * d ^ 2) + 2 * B ^ 2 * f ^ 2) :
    x + y + z ≤ e * (A ^ 2 * a ^ 2 + 2 * A ^ 2 * (b ^ 2 + d ^ 2)) + 2 * B ^ 2 * (c ^ 2 + f ^ 2) := by
  have h1 : 0 ≤ (e - 1) * (A ^ 2 * a ^ 2) := mul_nonneg (by linarith) (by positivity)
  linarith

theorem int_sq {f : ℂ → ℝ} (h1 : Continuous f) (h2 : HasCompactSupport f) : Integrable fun z => f z ^ 2 := by
  have e : (fun z => f z ^ 2) = f * f := funext fun z => sq (f z)
  rw [e]; exact (h1.mul h1).integrable_of_hasCompactSupport (h2.mul_right (f' := f))

theorem int_der {f : ℂ → ℝ} (h1 : smooth f) (h2 : HasCompactSupport f) (v : ℂ) : Integrable fun z => (fderiv ℝ f z v) ^ 2 :=
  int_sq ((h1.continuous_fderiv (by simp)).clm_apply continuous_const) (h2.fderiv_apply (𝕜 := ℝ) v)

theorem sq_bound {f : ℂ → ℝ} (h1 : Continuous f) (h2 : HasCompactSupport f) : ∃ A : ℝ, ∀ z, f z ^ 2 ≤ A ^ 2 := by
  obtain ⟨A, hA⟩ := h2.exists_bound_of_continuous h1
  refine ⟨A, fun z => ?_⟩
  have := hA z; rw [Real.norm_eq_abs] at this
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2

/-- The cut test: its energy is bounded, its square integral goes to zero. -/
theorem cut_energy (φ : PlaneTest) {χ : ℂ → ℝ} (hχ : smooth χ) (hc : HasCompactSupport χ) (z₀ : ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ T : PlaneTest, (∀ z, T z = χ ((ε⁻¹ : ℝ) • (z - z₀)) * φ z) →
      planeEnergy T ≤ M ∧ ∫ z, T z ^ 2 ≤ M * ε ^ 2 := by
  obtain ⟨A, a2⟩ := sq_bound φ.contDiff.continuous φ.hasCompactSupport
  obtain ⟨B, b2⟩ := sq_bound hχ.continuous hc
  obtain ⟨F, eF⟩ : ∃ F : ℂ → ℝ, F = fun z => A ^ 2 * χ z ^ 2 + 2 * A ^ 2 * ((fderiv ℝ χ z 1) ^ 2 + (fderiv ℝ χ z Complex.I) ^ 2) := ⟨_, rfl⟩
  obtain ⟨G, eG⟩ : ∃ G : ℂ → ℝ, G = fun z => 2 * B ^ 2 * ((fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z Complex.I) ^ 2) := ⟨_, rfl⟩
  have i1 : Integrable F := by
    rw [eF]; exact ((int_sq hχ.continuous hc).const_mul _).add (((int_der hχ hc 1).add (int_der hχ hc Complex.I)).const_mul _)
  have i2 : Integrable G := by
    rw [eG]; exact ((int_der φ.contDiff φ.hasCompactSupport 1).add (int_der φ.contDiff φ.hasCompactSupport Complex.I)).const_mul _
  have F0 : ∀ z, 0 ≤ F z := fun z => by rw [eF]; positivity
  have G0 : ∀ z, 0 ≤ G z := fun z => by rw [eG]; positivity
  have IF : 0 ≤ ∫ z, F z := integral_nonneg F0
  have IG : 0 ≤ ∫ z, G z := integral_nonneg G0
  refine ⟨(∫ z, F z) + ∫ z, G z, add_nonneg IF IG, fun ε hε h1 T hT => ?_⟩
  have hi : 1 ≤ (ε⁻¹) ^ 2 := one_le_pow₀ ((one_le_inv₀ hε).2 h1)
  have iF : Integrable fun z => F ((ε⁻¹ : ℝ) • (z - z₀)) :=
    (i1.comp_smul (inv_ne_zero hε.ne')).comp_sub_right z₀
  have T0 : ∀ z, T z ^ 2 ≤ F ((ε⁻¹ : ℝ) • (z - z₀)) := fun z => by rw [hT, eF]; exact alg_low (a2 z)
  have T1 : ∀ z, T z ^ 2 + (fderiv ℝ (fun w => T w) z 1) ^ 2 + (fderiv ℝ (fun w => T w) z Complex.I) ^ 2 ≤
      (ε⁻¹) ^ 2 * F ((ε⁻¹ : ℝ) • (z - z₀)) + G z := fun z => by
    have k3 : T z ^ 2 ≤ A ^ 2 * χ ((ε⁻¹ : ℝ) • (z - z₀)) ^ 2 := by
      rw [hT, mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right (a2 z) (sq_nonneg _)
    rw [eF, eG]
    exact alg_top hi k3 (cut_deriv φ hχ hT (a2 z) (b2 _) 1) (cut_deriv φ hχ hT (a2 z) (b2 _) Complex.I)
  constructor
  · calc planeEnergy T ≤ ∫ z, ((ε⁻¹) ^ 2 * F ((ε⁻¹ : ℝ) • (z - z₀)) + G z) :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) ((iF.const_mul _).add i2) (Eventually.of_forall T1)
      _ = _ := by
          rw [integral_add (iF.const_mul _) i2, integral_const_mul, int_scale F z₀ hε]
          field_simp
  · calc ∫ z, T z ^ 2 ≤ ∫ z, F ((ε⁻¹ : ℝ) • (z - z₀)) :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _) iF (Eventually.of_forall T0)
      _ = ε ^ 2 * ∫ z, F z := int_scale F z₀ hε
      _ ≤ _ := by nlinarith [mul_nonneg IG (sq_nonneg ε)]

/-- **Regularity -1/8 excludes a part at a point.** -/
theorem npp {k : Fld dWin} (h : NegSobolev (1 / 8) k) (z₀ : ℂ) : NoPointPart k z₀ := by
  intro φ χ hχ hc
  obtain ⟨C, hC, hk⟩ := h (tsupport φ) φ.tsupport_subset φ.hasCompactSupport
  obtain ⟨M, hM, hT⟩ := cut_energy (planeTest φ) hχ hc z₀
  let T : ℝ → Test dWin := fun ε => asTest dWin (fun z => χ ((ε⁻¹ : ℝ) • (z - z₀)) * φ z)
  have eT : ∀ ε z, T ε z = χ ((ε⁻¹ : ℝ) • (z - z₀)) * φ z := P230.cutTest_apply φ hχ z₀
  have sT : ∀ ε, tsupport (T ε) ⊆ tsupport φ := fun ε => by
    rw [show (T ε : ℂ → ℝ) = fun z => χ ((ε⁻¹ : ℝ) • (z - z₀)) * φ z from funext (eT ε)]
    exact tsupport_mul_subset_right
  have key : ∀ δ : ℝ, 0 < δ → ∀ᶠ ε : ℝ in 𝓝[>] 0, (k (T ε)) ^ 2 ≤ δ := fun δ hδ => by
    have hd : 0 < δ / (2 * C * (M + 1)) := by positivity
    obtain ⟨N, hN, hs⟩ := sob_split hd
    have l : Tendsto (fun ε : ℝ => C * (N * (M * ε ^ 2))) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun ε : ℝ => C * (N * (M * ε ^ 2)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [l.eventually (gt_mem_nhds (half_pos hδ)), Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε h1 h2
    obtain ⟨t1, t2⟩ := hT ε h2.1 h2.2 (planeTest (T ε)) (eT ε)
    have h3 := (hk (T ε) (sT ε)).trans (mul_le_mul_of_nonneg_left (hs (planeTest (T ε))) hC.le)
    have h4 : C * (δ / (2 * C * (M + 1)) * planeEnergy (planeTest (T ε))) ≤ δ / 2 := by
      have : C * (δ / (2 * C * (M + 1)) * (M + 1)) = δ / 2 := by field_simp
      rw [← this]
      gcongr
      linarith
    have h5 : C * (N * ∫ z, planeTest (T ε) z ^ 2) ≤ C * (N * (M * ε ^ 2)) := by gcongr
    rw [mul_add] at h3
    linarith
  have h0 : Tendsto (fun ε => (k (T ε)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun ε => ha.trans_le (sq_nonneg _), fun a ha => ?_⟩
    exact (key (a / 2) (half_pos ha)).mono fun ε h => h.trans_lt (half_lt_self ha)
  have h1 := Real.continuous_sqrt.continuousAt.tendsto.comp h0
  rw [Real.sqrt_zero] at h1
  refine tendsto_zero_iff_norm_tendsto_zero.2 (h1.congr fun ε => ?_)
  simp only [Function.comp_apply, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]; rfl

/-- **A free field of the disk has no part at any point.** -/
theorem npp_ae (c : ℝ) : ∀ᵐ k ∂gffLaw dWin (fun _ => c), ∀ z₀, NoPointPart k z₀ := by
  have hm : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => c) (dWin : Set ℂ) := fun z _ =>
    ⟨contDiffAt_const, Eventually.of_forall fun w => by simp⟩
  filter_upwards [Lib.N9_5Fin.neg_smooth P214.adm_disk hm] with k hk z₀
  exact npp (hk _ (by norm_num)) z₀

end CriticalFK.P1963
#print axioms CriticalFK.P1963.npp_ae
