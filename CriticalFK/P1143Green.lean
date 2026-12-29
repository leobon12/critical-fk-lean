import CriticalFK.P201Limit
import IGBlueprint.Lib.N30_2MeanAnchor
import IGBlueprint.Lib.N31_4

/-! P1143: Green variances on an admissible (possibly unbounded) window. A Poincaré inequality on
compact sets replaces the global one; disjoint pieces and small perturbations as in P201. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovExt
  LQGMetric.MarkovGauss LQGMetric.MarkovHarm QuantumZipper.GermZeroOne InteractingSLE.GFF
open IGBlueprint.Lib.N30_2PlanarSquare IGBlueprint.Lib.N30_2MeanAnchor
open scoped RealInnerProductSpace ENNReal

namespace CriticalFK.P1143
open P201

theorem grad_int {U : Set ℂ} {f : ℂ → ℝ} (hf : f ∈ zeroSpace U) :
    ∫ z, ‖fderiv ℝ f z‖ ^ 2 = (2 * Real.pi) * dirichletEnergyOn U f := by
  have : dirichletEnergyOn U f = (2 * Real.pi)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
    unfold dirichletEnergyOn; congr 1
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have h0 : f =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.1 fun hts => hz (hf.2.2 hts)
    rw [h0.fderiv_eq, fderiv_const_apply, norm_zero, zero_pow two_ne_zero]
  rw [this]; field_simp

theorem mem_square {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    z ∈ meshSquare (-(R + 1)) (-(R + 1)) (2 * (R + 1)) := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  show (z.re, z.im) ∈ Ioc (-(R + 1)) (-(R + 1) + 2 * (R + 1)) ×ˢ Ioc (-(R + 1)) (-(R + 1) + 2 * (R + 1))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> linarith [h1.1, h1.2, h2.1, h2.2]

section
variable {U : Window} (hU : ZBAdmissible U)
include hU

/-- A test pairs with the energy space through its variance. -/
theorem pair_sq (η : Test U) {f : ℂ → ℝ} (hf : f ∈ zeroSpace (U : Set ℂ)) :
    (∫ z, f z * η z) ^ 2 ≤ gv (U : Set ℂ) η * dirichletEnergyOn (U : Set ℂ) f := by
  obtain ⟨v, h1, h2⟩ := Adm.gv_riesz hU le_rfl η
  have hDN := isDNSpace_zeroSpace (U : Set ℂ)
  rw [← h2 f hf, h1, ← norm_gradFeat_sq (hDN.smooth _ hf) (hDN.energy _ hf), ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- **Poincaré's inequality on a compact set**, for an admissible window. -/
theorem local_poincare {K : Set ℂ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ zeroSpace (U : Set ℂ),
      ∫ z in K, f z ^ 2 ≤ C * dirichletEnergyOn (U : Set ℂ) f := by
  by_cases hne : (U : Set ℂ).Nonempty
  swap
  · refine ⟨1, one_pos, fun f hf => ?_⟩
    have h0 : ∀ z, f z = 0 := fun z => image_eq_zero_of_notMem_tsupport fun h => hne ⟨z, hf.2.2 h⟩
    simp only [h0, one_mul]
    simpa using P201.energy_nonneg (U : Set ℂ) f
  obtain ⟨η, hη⟩ := Lib.N31_4.exists_mass_one hne
  obtain ⟨R, hR0, hR⟩ := (hK.isBounded.union η.hasCompactSupport.isCompact.isBounded).subset_ball_lt 0 0
  set l : ℝ := 2 * (R + 1) with hl
  have hl0 : 0 < l := by rw [hl]; linarith
  set Q := meshSquare (-(R + 1)) (-(R + 1)) l with hQ
  have hin : ∀ z, z ∈ K ∪ tsupport (η : ℂ → ℝ) → z ∈ Q := fun z hz =>
    mem_square (mem_ball_zero_iff.1 (hR hz)).le
  have hQm : MeasurableSet Q := measurableSet_meshSquare _ _ _
  set G := gv (U : Set ℂ) η
  have hG : 0 ≤ G := Adm.gv_nonneg hU le_rfl η
  set M := ∫ z in Q, η z ^ 2
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  set P : ℝ := 2 * l ^ 2 * (2 * Real.pi) with hP
  have hP0 : 0 < P := by positivity
  refine ⟨2 * P + 2 * l ^ 2 * (2 * G + 2 * (P * M)), by positivity, fun f hf => ?_⟩
  set E := dirichletEnergyOn (U : Set ℂ) f with hE
  have hE0 : 0 ≤ E := P201.energy_nonneg _ _
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by exact_mod_cast le_top)
  have hfc : Continuous f := hf1.continuous
  set m : ℝ := (∫ z in Q, f z) / l ^ 2 with hm
  have a1 : ∫ z in Q, (f z - m) ^ 2 ≤ P * E := by
    refine (integral_sq_sub_mean hf1 (-(R + 1)) (-(R + 1)) hl0).trans ?_
    rw [hP, mul_assoc (2 * l ^ 2), ← grad_int hf]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral
      (Lib.N25_2.integrable_norm_fderiv_sq hf1 hf.2.1) (ae_of_all _ fun _ => sq_nonneg _)) (by positivity)
  have iQ : ∀ {g : ℂ → ℝ}, Continuous g → IntegrableOn g Q := fun hg => integrableOn_meshSquare hg _ _ _
  have mL : ∀ {g : ℂ → ℝ}, Continuous g → MemLp g 2 (volume.restrict Q) := fun hg =>
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 (iQ (hg.pow 2))
  have hηc : Continuous (η : ℂ → ℝ) := η.continuous
  have η0 : ∀ z ∉ Q, η z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hin z (Or.inr h))
  have a2 : ∫ z in Q, (f z - m) * η z = (∫ z, f z * η z) - m := by
    have e1 : ∫ z in Q, η z = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero η0, hη]
    have e2 : ∫ z in Q, f z * η z = ∫ z, f z * η z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [η0 z hz, mul_zero]
    have e3 : ∀ z, (f z - m) * η z = f z * η z - m * η z := fun z => by ring
    simp_rw [e3]
    have e4 := integral_sub (iQ (g := fun z => f z * η z) (hfc.mul hηc))
      (iQ (g := fun z => m * η z) (continuous_const.mul hηc))
    rw [e4, integral_const_mul, e1, e2, mul_one]
  have a3 : ((∫ z, f z * η z) - m) ^ 2 ≤ P * E * M := by
    rw [← a2]
    exact (sq_integral_mul_le (mL (hfc.sub continuous_const)) (mL hηc)).trans
      (mul_le_mul_of_nonneg_right a1 hM)
  have a4 := pair_sq hU η hf
  have a5 : m ^ 2 ≤ 2 * (G * E) + 2 * (P * E * M) := by
    nlinarith [sq_nonneg (2 * (∫ z, f z * η z) - m)]
  have a6 : ∫ z in Q, f z ^ 2 ≤ 2 * (∫ z in Q, (f z - m) ^ 2) + 2 * m ^ 2 * l ^ 2 := by
    have hsq : (∫ _z in Q, (1 : ℝ)) = l ^ 2 := square_area _ _ hl0.le
    rw [← hsq, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (iQ (by fun_prop)) (iQ (by fun_prop))]
    refine integral_mono (iQ (hfc.pow 2)) (iQ (by fun_prop)) fun z => ?_
    show f z ^ 2 ≤ 2 * (f z - m) ^ 2 + 2 * m ^ 2 * 1
    nlinarith [sq_nonneg (f z - 2 * m)]
  have a7 : ∫ z in K, f z ^ 2 ≤ ∫ z in Q, f z ^ 2 :=
    setIntegral_mono_set (iQ (hfc.pow 2)) (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall fun z hz => hin z (Or.inl hz))
  have a8 := mul_le_mul_of_nonneg_left a5 (show 0 ≤ 2 * l ^ 2 by positivity)
  calc _ ≤ _ := a7
    _ ≤ _ := a6
    _ ≤ 2 * (P * E) + 2 * l ^ 2 * (2 * (G * E) + 2 * (P * E * M)) := by linarith
    _ = _ := by ring

/-- The variance is bounded by the square integral, for tests which vanish off a fixed compact set. -/
theorem gv_le_l2 {K : Set ℂ} (hK : IsCompact K) : ∃ C : ℝ, 0 < C ∧ ∀ W : Window, W ≤ U →
    ∀ φ : Test U, (∀ z ∉ K, φ z = 0) → gv (W : Set ℂ) φ ≤ C * ∫ z in (W : Set ℂ), φ z ^ 2 := by
  obtain ⟨C, hC, hP⟩ := local_poincare hU hK
  refine ⟨C, hC, fun W hW φ hφ => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨f, hf, h⟩ := Adm.dual_ge hU hW φ hε
  have i1 := hP f (zs_mono (show (W : Set ℂ) ⊆ U from hW) hf)
  rw [energy_sub (show (W : Set ℂ) ⊆ U from hW) hf] at i1
  have h1 : Integrable fun z => C⁻¹ * K.indicator (fun z => f z ^ 2) z :=
    ((sq_int hf.1.continuous hf.2.1).indicator hK.measurableSet).const_mul _
  have h2 : Integrable fun z => C * (W : Set ℂ).indicator (fun z => φ z ^ 2) z :=
    ((sq_int φ.continuous φ.hasCompactSupport).indicator W.isOpen.measurableSet).const_mul _
  have h3 : Integrable fun z => 2 * (f z * φ z) := (zs_int hf φ.continuous).const_mul _
  have i2 : 2 * ∫ z, f z * φ z ≤ C⁻¹ * (∫ z in K, f z ^ 2) + C * ∫ z in (W : Set ℂ), φ z ^ 2 := by
    rw [← integral_indicator hK.measurableSet, ← integral_indicator W.isOpen.measurableSet,
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2]
    refine integral_mono h3 (h1.add h2) fun z => ?_
    show 2 * (f z * φ z) ≤ C⁻¹ * K.indicator (fun z => f z ^ 2) z +
      C * (W : Set ℂ).indicator (fun z => φ z ^ 2) z
    have n1 : 0 ≤ K.indicator (fun z => f z ^ 2) z := indicator_nonneg (fun _ _ => sq_nonneg _) z
    have n2 : 0 ≤ (W : Set ℂ).indicator (fun z => φ z ^ 2) z :=
      indicator_nonneg (fun _ _ => sq_nonneg _) z
    have n3 : 0 ≤ C⁻¹ * K.indicator (fun z => f z ^ 2) z +
      C * (W : Set ℂ).indicator (fun z => φ z ^ 2) z := by positivity
    by_cases hz : z ∈ (W : Set ℂ)
    · by_cases hzK : z ∈ K
      · rw [indicator_of_mem hz, indicator_of_mem hzK]
        have h4 : 0 ≤ C⁻¹ * (f z - C * φ z) ^ 2 := mul_nonneg (inv_nonneg.2 hC.le) (sq_nonneg _)
        have h5 : C⁻¹ * (f z - C * φ z) ^ 2 = C⁻¹ * f z ^ 2 + C * φ z ^ 2 - 2 * (f z * φ z) := by
          field_simp; ring
        linarith
      · rw [hφ z hzK] at *; simpa using n3
    · rw [show f z = 0 from image_eq_zero_of_notMem_tsupport fun h => hz (hf.2.2 h)]
      simpa using n3
  have i3 : C⁻¹ * ∫ z in K, f z ^ 2 ≤ dirichletEnergyOn (W : Set ℂ) f := by
    rw [inv_mul_le_iff₀ hC]; exact i1
  linarith

/-- **Disjoint pieces are independent.** -/
theorem gv_union {A B : Window} (hd : Disjoint (A : Set ℂ) (B : Set ℂ)) (hA : A ≤ U) (hB : B ≤ U)
    (φ : Test U) : gv ((A : Set ℂ) ∪ B) φ = gv (A : Set ℂ) φ + gv (B : Set ℂ) φ := by
  have hAB : A ⊔ B ≤ U := sup_le hA hB
  have hc := φ.continuous
  have e : ((A ⊔ B : Window) : Set ℂ) = (A : Set ℂ) ∪ B := rfl
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_of_forall_pos_le_add fun ε hε => ?_)
  · obtain ⟨f, hf, h⟩ := Adm.dual_ge hU hAB φ hε
    rw [e] at hf h
    obtain ⟨h1, h2, h3, h4⟩ := zs_split A.isOpen B.isOpen hd hf
    have i1 := Adm.dual_le hU hA φ h1
    have i2 := Adm.dual_le hU hB φ h2
    have i3 : ∫ z, f z * φ z = (∫ z, (A : Set ℂ).indicator f z * φ z) +
        ∫ z, (B : Set ℂ).indicator f z * φ z := by
      rw [← integral_add (zs_int h1 hc) (zs_int h2 hc)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show f z * φ z = _
      conv_lhs => rw [h3]
      simp [add_mul]
    linarith
  · obtain ⟨f, hf, h⟩ := Adm.dual_ge hU hA φ (half_pos hε)
    obtain ⟨g, hg, h'⟩ := Adm.dual_ge hU hB φ (half_pos hε)
    have hDN := isDNSpace_zeroSpace ((A : Set ℂ) ∪ B)
    have hf' := zs_mono (subset_union_left (t := (B : Set ℂ))) hf
    have hg' := zs_mono (subset_union_right (s := (A : Set ℂ))) hg
    have hfg : f + g ∈ zeroSpace ((A : Set ℂ) ∪ B) := hDN.add_mem _ hf' _ hg'
    have i1 := Adm.dual_le (W := A ⊔ B) hU hAB φ hfg
    obtain ⟨-, -, -, h4⟩ := zs_split A.isOpen B.isOpen hd hfg
    have zf : ∀ z ∉ (A : Set ℂ), f z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (hf.2.2 h)
    have zg : ∀ z ∉ (B : Set ℂ), g z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (hg.2.2 h)
    have hd' : ∀ z, z ∈ (A : Set ℂ) → z ∉ (B : Set ℂ) := fun z h1 h2 => hd.le_bot ⟨h1, h2⟩
    have e1 : (A : Set ℂ).indicator (f + g) = f := by
      funext z; by_cases h1 : z ∈ (A : Set ℂ)
      · simp [h1, zg z (hd' z h1)]
      · simp [h1, zf z h1]
    have e2 : (B : Set ℂ).indicator (f + g) = g := by
      funext z; by_cases h1 : z ∈ (B : Set ℂ)
      · simp [h1, zf z fun h => hd' z h h1]
      · simp [h1, zg z h1]
    rw [e1, e2] at h4
    have i3 : ∫ z, (f + g) z * φ z = (∫ z, f z * φ z) + ∫ z, g z * φ z := by
      rw [← integral_add (zs_int hf hc) (zs_int hg hc)]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp [add_mul])
    rw [e] at i1
    rw [h4, i3] at i1
    linarith

/-- Perturbations with small variance do not change the limit. -/
theorem gv_tendsto {W : Window} (hW : W ≤ U) (φ : Test U) {δ : ℕ → Test U}
    (h : Tendsto (fun n => gv (W : Set ℂ) (δ n)) atTop (𝓝 0)) :
    Tendsto (fun n => gv (W : Set ℂ) (δ n + φ)) atTop (𝓝 (gv (W : Set ℂ) φ)) := by
  have e : ∀ ψ : Test U, gv (W : Set ℂ) ψ = ‖Lib.N30_2AmbientCov.ambientRiesz W ψ‖ ^ 2 := fun ψ => by
    rw [← real_inner_self_eq_norm_sq, ← Lib.N26_1Fin.greenCov_eq hU hW]; rfl
  have h1 : Tendsto (fun n => Lib.N30_2AmbientCov.ambientRiesz W (δ n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 := (Real.continuous_sqrt.tendsto _).comp h
    rw [Real.sqrt_zero] at h2
    refine h2.congr fun n => ?_
    rw [Function.comp_apply, e, Real.sqrt_sq (norm_nonneg _)]
  simp only [e, Lib.N26_1Fin.ambientRiesz_add hU hW]
  have h3 := (h1.add_const (Lib.N30_2AmbientCov.ambientRiesz W φ)).norm.pow 2
  rwa [zero_add] at h3

end
end CriticalFK.P1143
