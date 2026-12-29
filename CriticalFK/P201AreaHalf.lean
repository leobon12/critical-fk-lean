import CriticalFK.P201Fill

/-! P201: the mean identity for a revealed layer, and the area of the two kinds of cells of a
half-layer: equal in expectation. (The earlier content of P201Area, used by P201Half.) -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open IGBlueprint.Lib.N27_1Fin (cis_cont norm_cis_one)
open scoped Classical ENNReal

namespace CriticalFK.P201.AreaHalf

variable {V : Window}

theorem charG_deriv (a v : ℝ) : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℂ) *
    (charGaussian (((n + 1 : ℕ) : ℝ)⁻¹ * a) ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 * v) - 1)) atTop
      (𝓝 (Complex.I * a)) := by
  have h1 : HasDerivAt (fun s : ℝ => charGaussian (s * a) (s ^ 2 * v)) (Complex.I * a) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => Complex.I * ((s * a : ℝ) : ℂ) - ((s ^ 2 * v : ℝ) : ℂ) / 2)
        (Complex.I * a) 0 := by
      have h3 : HasDerivAt (fun s : ℝ => s * a) a 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const a
      have h4 : HasDerivAt (fun s : ℝ => s ^ 2 * v) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const v
      have h := (h3.ofReal_comp.const_mul Complex.I).sub (h4.ofReal_comp.div_const 2)
      refine HasDerivAt.congr_deriv h ?_
      simp
    have h5 := h2.cexp
    simpa [charGaussian] using h5
  have h6 := hasDerivAt_iff_tendsto_slope_zero.1 h1
  have h7 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
    · exact inv_ne_zero (by positivity)
  refine (h6.comp h7).congr fun n => ?_
  have h8 : charGaussian (0 * a) (0 ^ 2 * v) = 1 := by simp [charGaussian]
  show ((((n + 1 : ℕ) : ℝ))⁻¹)⁻¹ • (charGaussian ((0 + _) * a) ((0 + _) ^ 2 * v) - _) = _
  rw [h8, zero_add, inv_inv, Complex.real_smul]
  push_cast; rfl

theorem charG_bound {a v K : ℝ} (ha : |a| ≤ K) (hv : |v| ≤ K) (hK : 1 ≤ K) {n : ℕ} (hn : 2 * K ≤ n) :
    ‖((n + 1 : ℕ) : ℂ) * (charGaussian (((n + 1 : ℕ) : ℝ)⁻¹ * a) ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 * v) - 1)‖
      ≤ 4 * K := by
  set s : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ with hs
  have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hs0 : 0 < s := inv_pos.2 hn0
  have hs1 : s * (2 * K) ≤ 1 := by
    rw [hs, inv_mul_le_iff₀ hn0]; push_cast; linarith
  have hsK : s ≤ 1 := by nlinarith
  have h1 : ‖Complex.I * ((s * a : ℝ) : ℂ) - ((s ^ 2 * v : ℝ) : ℂ) / 2‖ ≤ s * (2 * K) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hs0, abs_of_nonneg (sq_nonneg s)]
    have h2 : s ^ 2 * |v| ≤ s * K := by
      have : s ^ 2 ≤ s := by nlinarith
      exact mul_le_mul this hv (abs_nonneg _) hs0.le
    have h3 : s * |a| ≤ s * K := mul_le_mul_of_nonneg_left ha hs0.le
    have h4 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h4]
    have : 0 ≤ s ^ 2 * |v| := by positivity
    linarith
  have h2 := Complex.norm_exp_sub_one_le (h1.trans hs1)
  rw [norm_mul, Complex.norm_natCast]
  have h3 : ‖charGaussian (s * a) (s ^ 2 * v) - 1‖ ≤ 2 * (s * (2 * K)) := h2.trans (by linarith)
  calc ((n + 1 : ℕ) : ℝ) * _ ≤ ((n + 1 : ℕ) : ℝ) * (2 * (s * (2 * K))) := by gcongr
    _ = 4 * K := by rw [hs]; field_simp; ring

/-- **The mean identity.** -/
theorem mean_id (hV : Bornology.IsBounded (points V)) {ℓ B : ℝ} (hB : 0 ≤ B) {S : Set ℝ}
    (hS : ∀ s ∈ S, |s| ≤ B) {F : Fld V → Layer} (hF : IsRev V (gffLaw V fun _ => ℓ) S F)
    (hP : IsProbabilityMeasure (gffLaw V fun _ => ℓ)) (φ : Test V) :
    ∫ T, (∫ z, clip B (layerMean V (F T) z) * φ z) ∂gffLaw V (fun _ => ℓ) = ℓ * ∫ z, φ z := by
  set P := gffLaw V (fun _ => ℓ)
  have hp := presc_layer (U := V) hV hB
  set a : Fld V → ℝ := fun T => ∫ z, clip B (layerMean V (F T) z) * φ z
  set v : Fld V → ℝ := fun T => gv (off V (F T) : Set ℂ) φ
  have ma : Measurable a := (hp.mm φ).comp hF.meas
  have mv : Measurable v := (hp.mg φ).comp hF.meas
  set K : ℝ := 1 + B * (∫ z, |φ z|) + gv (V : Set ℂ) φ
  have hgV := gv_nonneg (U := V) hV le_rfl φ
  have hI0 : 0 ≤ ∫ z, |φ z| := integral_nonneg fun _ => abs_nonneg _
  have haK : ∀ T, |a T| ≤ K := fun T => by
    have h1 : |a T| ≤ ∫ z, B * |φ z| := by
      refine norm_integral_le_of_norm_le (f := fun z => clip B (layerMean V (F T) z) * φ z)
        ((test_int φ).abs.const_mul B) (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (clip_abs hB _) (abs_nonneg _)
    rw [integral_const_mul] at h1
    linarith
  have hvK : ∀ T, |v T| ≤ K := fun T => by
    rw [abs_of_nonneg (gv_nonneg hV (off_le _ _) φ)]
    have := gv_mono hV (off_le V (F T)) le_rfl φ
    have h2 : 0 ≤ B * ∫ z, |φ z| := mul_nonneg hB hI0
    linarith
  have hK : 1 ≤ K := by have h2 : 0 ≤ B * ∫ z, |φ z| := mul_nonneg hB hI0; linarith
  -- the characters at small multiples
  have h1 : ∀ s : ℝ, ∫ T, charGaussian (s * a T) (s ^ 2 * v T) ∂P =
      charGaussian (s * (ℓ * ∫ z, φ z)) (s ^ 2 * gv (V : Set ℂ) φ) := by
    intro s
    have h2 := hF.idt hB hS univ MeasurableSet.univ (s • φ)
    rw [preimage_univ, setIntegral_univ, setIntegral_univ] at h2
    have h3 := Lib.N26_1Fin.gff_char (adm hV) (Lib.N25_2.gff_gffLaw (adm hV)
      ((locallyIntegrable_const ℓ).locallyIntegrableOn (points V))) (s • φ)
    have e1 : ∀ m : ℂ → ℝ, ∫ z, m z * (s • φ : Test V) z = s * ∫ z, m z * φ z := fun m => by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => by show m z * (s * φ z) = _; ring)
    have e2 : ∀ T, charGaussian (s * a T) (s ^ 2 * v T) =
        charGaussian (∫ z, clip B (layerMean V (F T) z) * (s • φ : Test V) z)
          (gv (off V (F T) : Set ℂ) (s • φ)) := fun T => by
      rw [e1 fun z => clip B (layerMean V (F T) z), gv_smul]
    have e3 : charGaussian (s * (ℓ * ∫ z, φ z)) (s ^ 2 * gv (V : Set ℂ) φ) =
        charGaussian (∫ z, ℓ * (s • φ : Test V) z) (greenCov (points V) (s • φ : Test V) (s • φ : Test V)) := by
      rw [e1 fun _ => ℓ, integral_const_mul]
      congr 1
      exact (gv_smul (V : Set ℂ) φ s).symm
    simp only [e2]
    rw [e3]
    exact h2.symm.trans h3
  have h4 : Tendsto (fun n : ℕ => ∫ T, ((n + 1 : ℕ) : ℂ) *
      (charGaussian (((n + 1 : ℕ) : ℝ)⁻¹ * a T) ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 * v T) - 1) ∂P) atTop
      (𝓝 (∫ T, Complex.I * a T ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 4 * K)
      (Eventually.of_forall fun n => ?_) ?_ (integrable_const _) (ae_of_all _ fun T => charG_deriv _ _)
    · exact (measurable_const.mul ((charG_cont.measurable.comp ((ma.const_mul _).prodMk
        (mv.const_mul _))).sub_const _)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop ⌈2 * K⌉₊] with n hn
      exact ae_of_all _ fun T => charG_bound (haK T) (hvK T) hK ((Nat.le_ceil _).trans (by exact_mod_cast hn))
  have h5 := charG_deriv (ℓ * ∫ z, φ z) (gv (V : Set ℂ) φ)
  have h6 : ∀ n : ℕ, ∫ T, ((n + 1 : ℕ) : ℂ) *
      (charGaussian (((n + 1 : ℕ) : ℝ)⁻¹ * a T) ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 * v T) - 1) ∂P =
      ((n + 1 : ℕ) : ℂ) * (charGaussian (((n + 1 : ℕ) : ℝ)⁻¹ * (ℓ * ∫ z, φ z))
        ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 * gv (V : Set ℂ) φ) - 1) := by
    intro n
    have hi : Integrable (fun T => charGaussian (((n + 1 : ℕ) : ℝ)⁻¹ * a T)
        ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 * v T)) P :=
      Integrable.of_bound (charG_cont.measurable.comp ((ma.const_mul _).prodMk
        (mv.const_mul _))).aestronglyMeasurable 1 (ae_of_all _ fun T => norm_charG
          (mul_nonneg (sq_nonneg _) (gv_nonneg hV (off_le _ _) φ)))
    rw [integral_const_mul, integral_sub hi (integrable_const _), h1]
    simp
  simp only [h6] at h4
  have h7 := tendsto_nhds_unique h4 h5
  rw [integral_const_mul] at h7
  have h8 := mul_left_cancel₀ Complex.I_ne_zero h7
  have h9 : ((∫ T, a T ∂P : ℝ) : ℂ) = ((ℓ * ∫ z, φ z : ℝ) : ℂ) := by
    rw [← h8]; exact (integral_ofReal).symm
  exact_mod_cast h9

/-- The area of the cells with a label in `E`. -/
def ar (V : Window) (E : Set ℝ) (a : Layer) : ℝ≥0∞ :=
  volume {z | z ∈ off V a ∧ a.label (ix (off V a) z) ∈ E}

theorem ar_set_meas {X : Type} [MeasurableSpace X] {E : Set ℝ} (hE : MeasurableSet E) {W : X → Window}
    {A : X → Layer} (hW : Measurable W) (hA : Measurable A) :
    MeasurableSet {q : X × ℂ | q.2 ∈ off (W q.1) (A q.1) ∧ (A q.1).label (ix (off (W q.1) (A q.1)) q.2) ∈ E} := by
  have h1 : Measurable fun q : X × ℂ => off (W q.1) (A q.1) :=
    meas_off.comp ((hW.comp measurable_fst).prodMk (hA.comp measurable_fst))
  have h2 := meas_diag (meas_ix2 h1 measurable_snd) (f := fun n (q : X × ℂ) => (A q.1).label n)
    fun n => (meas_lab n).comp (hA.comp measurable_fst)
  exact (meas_mem3 h1 measurable_snd).inter (h2 hE)

theorem meas_ar {X : Type} [MeasurableSpace X] {E : Set ℝ} (hE : MeasurableSet E) {W : X → Window}
    {A : X → Layer} (hW : Measurable W) (hA : Measurable A) : Measurable fun x => ar (W x) E (A x) :=
  measurable_measure_prodMk_left (ν := (volume : Measure ℂ)) (ar_set_meas hE hW hA)

theorem ar_le (E : Set ℝ) (a : Layer) : ar V E a ≤ volume (V : Set ℂ) :=
  measure_mono fun _ h => off_le _ _ h.1

end CriticalFK.P201.AreaHalf
