import CriticalFK.P209SideId
import CriticalFK.P209Bumps
import CriticalFK.P209Char

/-! P209: given a wall, the law of the lift and the cut layer; all tests, the mean, and the bound for the height. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl)
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

/-- **The mean from the characters.** -/
theorem mean_of_chars {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {a v : Ω → ℝ} {m g K : ℝ}
    (ma : Measurable a) (mv : Measurable v) (haK : ∀ᵐ T ∂P, |a T| ≤ K) (hvK : ∀ᵐ T ∂P, |v T| ≤ K)
    (hv0 : ∀ᵐ T ∂P, 0 ≤ v T) (hK : 1 ≤ K)
    (h1 : ∀ s : ℝ, ∫ T, charGaussian (s * a T) (s ^ 2 * v T) ∂P = charGaussian (s * m) (s ^ 2 * g)) :
    ∫ T, a T ∂P = m := by
  have h4 : Tendsto (fun n : ℕ => ∫ T, ((n + 1 : ℕ) : ℂ) *
      (charGaussian (((n + 1 : ℕ) : ℝ)⁻¹ * a T) ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 * v T) - 1) ∂P) atTop
      (𝓝 (∫ T, Complex.I * a T ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 4 * K)
      (Eventually.of_forall fun n => ?_) ?_ (integrable_const _) (ae_of_all _ fun T => P209.charG_deriv _ _)
    · exact (measurable_const.mul ((cont_char.measurable.comp ((ma.const_mul _).prodMk
        (mv.const_mul _))).sub_const _)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop ⌈2 * K⌉₊] with n hn
      filter_upwards [haK, hvK] with T h2 h3
      exact P209.charG_bound h2 h3 hK ((Nat.le_ceil _).trans (by exact_mod_cast hn))
  have h5 := P209.charG_deriv m g
  have h6 : ∀ n : ℕ, ∫ T, ((n + 1 : ℕ) : ℂ) *
      (charGaussian (((n + 1 : ℕ) : ℝ)⁻¹ * a T) ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 * v T) - 1) ∂P =
      ((n + 1 : ℕ) : ℂ) * (charGaussian (((n + 1 : ℕ) : ℝ)⁻¹ * m) ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 * g) - 1) := by
    intro n
    have hi : Integrable (fun T => charGaussian (((n + 1 : ℕ) : ℝ)⁻¹ * a T)
        ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 * v T)) P :=
      Integrable.of_bound (cont_char.measurable.comp ((ma.const_mul _).prodMk
        (mv.const_mul _))).aestronglyMeasurable 1 (hv0.mono fun T h => norm_charGaussian_le _
          (mul_nonneg (sq_nonneg _) h))
    rw [integral_const_mul, integral_sub hi (integrable_const _), h1]
    simp
  simp only [h6] at h4
  have h7 := tendsto_nhds_unique h4 h5
  rw [integral_const_mul] at h7
  have h8 := mul_left_cancel₀ Complex.I_ne_zero h7
  have h9 : ((∫ T, a T ∂P : ℝ) : ℂ) = ((m : ℝ) : ℂ) := by
    rw [← h8]; exact (integral_ofReal).symm
  exact_mod_cast h9

theorem approx_test {V : Window} (φ : Test V) : ∃ (F : Finset (ℕ × ℕ)) (j : ℕ → ℕ × ℕ) (ψ : ℕ → Test V),
    (∀ i, (τ F (j i) : ℂ → ℝ) = ψ i) ∧ Tendsto ψ atTop (𝓝 φ) := by
  obtain ⟨F, hF, hFV⟩ := exists_fb φ.hasCompactSupport.isCompact V.isOpen φ.tsupport_subset
  have hle : fb F ≤ V := (fb_sub_kb F).trans hFV
  let φ' : Test (fb F) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hF⟩
  obtain ⟨j, hj⟩ := Lib.N27_1Fin.exists_seq_test φ'
  refine ⟨F, j, fun i => testIncl (fb F) V (distGen (fb F) (j i)), fun i => ?_, ?_⟩
  · show (testIncl (fb F) ⊤ (distGen (fb F) (j i)) : ℂ → ℝ) = _
    rw [coe_testIncl le_top, coe_testIncl hle]
  · have h3 := ((testIncl (fb F) V).continuous.tendsto φ').comp hj
    have e : testIncl (fb F) V φ' = φ := TestFunction.ext fun z => by rw [coe_testIncl hle]; rfl
    rwa [e] at h3

/-- The value given a layer. -/
def vl (V : Window) (A : Layer) (φ : ℂ → ℝ) : ℂ :=
  charGaussian (∫ z, layerMean V A z * φ z) (greenCov (points (offL V A)) φ φ)

/-- The law of the layer and the law of the field given the layer. -/
structure Cpl (V : Window) (c c' : ℝ) (K₁ : Measure Layer) (K₂ : Kernel Layer PlaneField) : Prop where
  lay : ∀ᵐ A ∂K₁, ValidLayer V A ∧ volume (A.trace ∩ points V) = 0 ∧ IsConnected (A.trace ∪ (points V)ᶜ) ∧
    ∀ n, CellIndex V A n → A.label n = c' - 2 * heightGap ∨ A.label n = c' + 2 * heightGap
  chr : ∀ᵐ A ∂K₁, ∀ (F : Finset (ℕ × ℕ)) (j : ℕ × ℕ), tsupport (τ F j : ℂ → ℝ) ⊆ points V →
    ∫ k, cis (k (τ F j)) ∂K₂ A = vl V A (τ F j)
  tot : ∀ (F : Finset (ℕ × ℕ)) (j : ℕ × ℕ), tsupport (τ F j : ℂ → ℝ) ⊆ points V →
    ∫ A, vl V A (τ F j) ∂K₁ = charGaussian (c * mass (τ F j)) (greenCov (points V) (τ F j) (τ F j))

section
variable {V : Window} (hV : ZBAdmissible V)
include hV

theorem green_nonneg (A : Layer) (φ : Test V) : 0 ≤ greenCov (points (offL V A)) φ φ :=
  P201.Adm.gv_nonneg hV (offL_le V A) φ

theorem vl_norm (A : Layer) (φ : Test V) : ‖vl V A φ‖ ≤ 1 := norm_charGaussian_le _ (green_nonneg hV A φ)

theorem vl_tendsto {A : Layer} {c a b : ℝ} (hl : ∀ n, CellIndex V A n → A.label n = c - a ∨ A.label n = c + b)
    {ψ : ℕ → Test V} {φ : Test V} (h : Tendsto ψ atTop (𝓝 φ)) :
    Tendsto (fun i => vl V A (ψ i)) atTop (𝓝 (vl V A φ)) := by
  have h1 : Tendsto (fun i => ∫ z, layerMean V A z * ψ i z) atTop (𝓝 (∫ z, layerMean V A z * φ z)) := by
    simp only [← Lib.N25_2.regular_apply (locInt_layerMean hl (points V))]
    exact ((regular V (layerMean V A)).continuous.tendsto φ).comp h
  exact (cont_char.tendsto _).comp (h1.prodMk_nhds (Lib.N27_1Fin.tendsto_cov hV (offL_le V A) h))

variable {c c' : ℝ} {K₁ : Measure Layer} [IsProbabilityMeasure K₁] {K₂ : Kernel Layer PlaneField} [IsMarkovKernel K₂]
  (hC : Cpl V c c' K₁ K₂)
include hC

omit [IsProbabilityMeasure K₁] in
theorem chr_all : ∀ᵐ A ∂K₁, ∀ φ : Test V, ∫ k, cis (restrictField V k φ) ∂K₂ A = vl V A φ := by
  filter_upwards [hC.lay, hC.chr] with A h1 h2 φ
  obtain ⟨F, j, ψ, hψ, hlim⟩ := approx_test φ
  have hφ : ∀ (k : PlaneField) (χ : Test V), restrictField V k χ = k (testIncl V ⊤ χ) := fun k χ => by
    rw [Lib.N25_2.restrictField_eq le_top]; rfl
  have hev : ∀ i, τ F (j i) = testIncl V ⊤ (ψ i) := fun i => TestFunction.ext fun z => by
    rw [hψ, coe_testIncl le_top]
  have h4 : ∀ i, ∫ k, cis (k (testIncl V ⊤ (ψ i))) ∂K₂ A = vl V A (ψ i) := fun i => by
    have h5 := h2 F (j i) (by rw [hψ]; exact (ψ i).tsupport_subset)
    rw [← hev, h5, hψ]
  have h8 : Tendsto (fun i => ∫ k, cis (k (testIncl V ⊤ (ψ i))) ∂K₂ A) atTop
      (𝓝 (∫ k, cis (k (testIncl V ⊤ φ)) ∂K₂ A)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun h => (Lib.N27_1Fin.norm_cis_one _).le) (ae_of_all _ fun T => ?_)
    · exact (Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply _)).aestronglyMeasurable
    · exact (Lib.N27_1Fin.cis_cont.tendsto _).comp ((T.continuous.tendsto _).comp
        (((testIncl V ⊤).continuous.tendsto φ).comp hlim))
  simp only [hφ]
  exact tendsto_nhds_unique h8 ((vl_tendsto hV h1.2.2.2 hlim).congr fun i => (h4 i).symm)

omit hC in
omit [IsProbabilityMeasure K₁] [IsMarkovKernel K₂] in
theorem vl_meas (φ : Test V) : Measurable fun A => vl V A φ := by
  have h := measurable_cc V (testIncl V ⊤ φ)
  simp only [coe_testIncl le_top] at h
  exact h

omit [IsMarkovKernel K₂] in
theorem tot_all (φ : Test V) : ∫ A, vl V A φ ∂K₁ = charGaussian (c * ∫ z, φ z) (greenCov (points V) φ φ) := by
  obtain ⟨F, j, ψ, hψ, hlim⟩ := approx_test φ
  have h4 : ∀ i, ∫ A, vl V A (ψ i) ∂K₁ = charGaussian (∫ z, c * ψ i z) (greenCov (points V) (ψ i) (ψ i)) := fun i => by
    have h5 := hC.tot F (j i) (by rw [hψ]; exact (ψ i).tsupport_subset)
    unfold mass at h5
    rw [hψ] at h5
    rw [h5, integral_const_mul]
  have h6 : Tendsto (fun i => ∫ z, c * ψ i z) atTop (𝓝 (∫ z, c * φ z)) := by
    simp only [← Lib.N25_2.regular_apply (locInt_const c (points V))]
    exact ((regular V fun _ => c).continuous.tendsto φ).comp hlim
  have h7 := (cont_char.tendsto _).comp (h6.prodMk_nhds (Lib.N27_1Fin.tendsto_cov hV le_rfl hlim))
  have h8 : Tendsto (fun i => ∫ A, vl V A (ψ i) ∂K₁) atTop (𝓝 (∫ A, vl V A φ ∂K₁)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun A => vl_norm hV A _) ?_
    · exact (vl_meas hV _).aestronglyMeasurable
    · filter_upwards [hC.lay] with A h1 using vl_tendsto hV h1.2.2.2 hlim
  rw [← integral_const_mul]
  exact tendsto_nhds_unique h8 (h7.congr fun i => (h4 i).symm)

omit [IsMarkovKernel K₂] in
/-- **The mean identity.** -/
theorem mean_all (φ : Test V) : ∫ A, (∫ z, layerMean V A z * φ z) ∂K₁ = c * ∫ z, φ z := by
  set Mm : ℝ := |c'| + |2 * heightGap| + |2 * heightGap| with hMm
  have hI0 : 0 ≤ ∫ z, |φ z| := integral_nonneg fun _ => abs_nonneg _
  have hi : Integrable fun z => φ z := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hgV := P201.Adm.gv_nonneg hV le_rfl φ
  have hM0 : 0 ≤ Mm := by positivity
  have hp : 0 ≤ Mm * ∫ z, |φ z| := mul_nonneg hM0 hI0
  have hgm : Measurable fun A : Layer => greenCov (points (offL V A)) φ φ :=
    (Lib.N21_2Fin.measurable_greenCov_open (Ω := Layer) (U := fun A => (offL V A : Set ℂ)) (fun A => (offL V A).isOpen)
      (fun K hK => (measurable_offL.comp (measurable_const.prodMk measurable_id)) (MoT.S05M2.meas_sub hK)) _ _)
  refine mean_of_chars (K := 1 + Mm * (∫ z, |φ z|) + greenCov (points V) φ φ) (g := greenCov (points V) φ φ)
    (measurable_mean φ) hgm ?_ (ae_of_all _ fun A => ?_) (ae_of_all _ fun A => green_nonneg hV A φ) ?_ fun s => ?_
  · filter_upwards [hC.lay] with A hA
    have h1 : |∫ z, layerMean V A z * φ z| ≤ ∫ z, Mm * |φ z| := by
      refine norm_integral_le_of_norm_le (f := fun z => layerMean V A z * φ z) (hi.abs.const_mul Mm) (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_layerMean_le hA.2.2.2 z) (abs_nonneg _)
    rw [integral_const_mul] at h1
    have : 0 ≤ greenCov (points V) φ φ := hgV
    linarith
  · rw [abs_of_nonneg (green_nonneg hV A φ)]
    have h1 : greenCov (points (offL V A)) φ φ ≤ greenCov (points V) φ φ := P201.Adm.gv_mono hV (offL_le V A) le_rfl φ
    linarith
  · have : 0 ≤ greenCov (points V) φ φ := hgV
    linarith
  · have h2 := tot_all hV hC (s • φ)
    have e1 : ∀ f : ℂ → ℝ, ∫ z, f z * (s • φ : Test V) z = s * ∫ z, f z * φ z := fun f => by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => by show f z * (s * φ z) = _; ring)
    have e2 : ∀ D : Set ℂ, greenCov D (s • φ : Test V) (s • φ : Test V) = s ^ 2 * greenCov D φ φ := fun D =>
      Lib.N29_7.Limit.zeroGFFTestCov_smul_any D φ s
    have e3 : ∫ z, (s • φ : Test V) z = s * ∫ z, φ z := integral_const_mul s _
    have e4 : ∀ A, vl V A (s • φ : Test V) = charGaussian (s * ∫ z, layerMean V A z * φ z)
        (s ^ 2 * greenCov (points (offL V A)) φ φ) := fun A => by unfold vl; rw [e1, e2]
    simp only [e4, e2, e3] at h2
    rw [h2]; congr 1; ring

omit [IsMarkovKernel K₂] in
/-- **The height of the parent is near the height of the wall.** -/
theorem height_near (hne : (points V).Nonempty) : c' - 2 * heightGap ≤ c ∧ c ≤ c' + 2 * heightGap := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨ρ, hρ, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (V.isOpen.mem_nhds hw)
  have hts : tsupport (bt w ρ : ℂ → ℝ) ⊆ points V := by rw [tsupport_bt hρ]; exact hs
  let φ : Test V := ⟨bt w ρ, (bt w ρ).contDiff, (bt w ρ).hasCompactSupport, hts⟩
  have h0 : ∀ z, 0 ≤ φ z := bt_nonneg w ρ
  have hm : 0 < ∫ z, φ z := lt_of_lt_of_le (by positivity) (mass_bt (w := w) hρ)
  have hi : Integrable fun z => φ z := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have h1 := mean_all hV hC φ
  have hg := heightGap_pos'
  have key : ∀ᵐ A ∂K₁, (c' - 2 * heightGap) * ∫ z, φ z ≤ ∫ z, layerMean V A z * φ z ∧
      ∫ z, layerMean V A z * φ z ≤ (c' + 2 * heightGap) * ∫ z, φ z := by
    filter_upwards [hC.lay] with A hA
    obtain ⟨-, h2, -, h3⟩ := hA
    have hmi : Integrable fun z => layerMean V A z * φ z := by
      refine hi.bdd_mul (c := |c'| + |2 * heightGap| + |2 * heightGap|)
        (measurable_layerMean_z _ _).aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs]; exact abs_layerMean_le h3 z
    have h4 : ∀ᵐ z, (c' - 2 * heightGap) * φ z ≤ layerMean V A z * φ z ∧
        layerMean V A z * φ z ≤ (c' + 2 * heightGap) * φ z := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with z hz
      by_cases hzV : z ∈ points V
      · obtain ⟨n, hn⟩ := exists_cell (A := A) (show z ∈ points V \ A.trace from ⟨hzV, fun h => hz ⟨h, hzV⟩⟩)
        rw [layerMean_of_mem hn]
        have := h0 z
        rcases h3 n (index_of_mem hn) with h | h <;> rw [h] <;> constructor <;> nlinarith
      · have h5 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hzV (hts h)
        rw [h5]; simp
    rw [← integral_const_mul, ← integral_const_mul]
    exact ⟨integral_mono_ae (hi.const_mul _) hmi (h4.mono fun _ h => h.1),
      integral_mono_ae hmi (hi.const_mul _) (h4.mono fun _ h => h.2)⟩
  have hint : Integrable (fun A => ∫ z, layerMean V A z * φ z) K₁ := by
    refine Integrable.of_bound (measurable_mean φ).aestronglyMeasurable
      (|(c' - 2 * heightGap) * ∫ z, φ z| + |(c' + 2 * heightGap) * ∫ z, φ z|) (key.mono fun A h => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le ((c' - 2 * heightGap) * ∫ z, φ z), abs_nonneg ((c' + 2 * heightGap) * ∫ z, φ z)]
    · linarith [le_abs_self ((c' + 2 * heightGap) * ∫ z, φ z), abs_nonneg ((c' - 2 * heightGap) * ∫ z, φ z)]
  have h5 := integral_mono_ae (integrable_const _) hint (key.mono fun _ h => h.1)
  have h6 := integral_mono_ae hint (integrable_const _) (key.mono fun _ h => h.2)
  rw [h1, integral_const, probReal_univ, one_smul] at h5 h6
  exact ⟨le_of_mul_le_mul_right h5 hm, le_of_mul_le_mul_right h6 hm⟩
end

end CriticalFK.P209
