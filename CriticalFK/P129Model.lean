import CriticalFK.P129ModelM
import CriticalFK.P129Chain
import CriticalFK.P120Network
import MoT.S03A5

/-! The tail of the majorant of the model, and the access. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.S04

/-- The majorant with the coarse links in the small box. -/
def mT (γ θ : ℝ) (h : PlaneField) : ℝ≥0∞ := slabIn Bx γ θ (modelProxy γ h) (modelBoundary γ h)

theorem mT_ge (γ θ : ℝ) (h : PlaneField) : slabMajorant γ θ (modelProxy γ h) (modelBoundary γ h) ≤ mT γ θ h := by
  rw [← slabIn_coarseBox]; exact slabIn_anti Bx_coarse γ θ _

theorem bandSum_nonneg {A : ℝ} (hA : 0 < A) (c : ℝ) : 0 ≤ bandSum A c :=
  tsum_nonneg fun J => by positivity

theorem model_tail (hg : U4_10_grid) (hv : U4_10_visits) (hct : U4_2_coarse_tilt) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∃ C > 0, ∃ b ≥ 0, ∀ γ ∈ Ioc γ₀ (2 : ℝ), ∀ y ≥ 1,
      pinnedLaw {h | ENNReal.ofReal (C * Real.exp (deficit θ * y)) < 10 * mT γ θ h} ≤
        ENNReal.ofReal (C * (1 + y) ^ b * Real.exp (-y)) := by
  have hd := deficit_pos hθ
  obtain ⟨γ₁, hγ₁, C₁, hC₁, b₁, hb₁, h1⟩ := hg θ hθ
  obtain ⟨A, hA, C₂, hC₂, b₂, hb₂, h2⟩ := hv
  obtain ⟨γ₃, hγ₃, K, hK, h3⟩ := coarse_ratio hct hθ (p := (deficit θ)⁻¹) (by positivity)
  set S := bandSum A (deficit θ / 3)
  have hS : 0 ≤ S := bandSum_nonneg hA _
  set C := 10 * (C₁ * S + 1) + (C₁ + C₂ + K.toReal) with hC
  have hK0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  have hCS : 0 ≤ C₁ * S := by positivity
  refine ⟨max γ₁ γ₃, ⟨lt_max_of_lt_left hγ₁.1, max_lt hγ₁.2 hγ₃.2⟩, C, by positivity, max b₁ b₂, le_max_of_le_left hb₁, fun γ hγ y hy => ?_⟩
  obtain ⟨G₁, mG₁, p1, sG₁, k1⟩ := h1 γ ⟨(le_max_left _ _).trans_lt hγ.1, hγ.2⟩ y hy
  obtain ⟨G₂, mG₂, p2, sG₂, k2⟩ := h2 y hy
  have h3 := h3 γ ⟨(le_max_right _ _).trans_lt hγ.1, hγ.2⟩
  set Y : PlaneField → ℝ≥0∞ := fun h => coarseIn Bx (modelProxy γ h) / modelBoundary γ h (Ioo 1 2) ^ alpha γ θ with hY
  have mY : AEMeasurable Y pinnedLaw := (coarse_aem γ).div ((mass_meas γ 1 2).pow_const _).aemeasurable
  have p3 : pinnedLaw {h | ENNReal.ofReal (Real.exp y) ≤ Y h ^ (deficit θ)⁻¹} ≤ ENNReal.ofReal (K.toReal * Real.exp (-y)) := by
    refine (meas_ge_le_lintegral_div (mY.pow_const _) (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).trans ?_
    rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_toReal hK, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _), div_eq_mul_inv]
    exact mul_le_mul_left h3 _
  have hsub : {h | ENNReal.ofReal (C * Real.exp (deficit θ * y)) < 10 * mT γ θ h} ⊆
      G₁ᶜ ∪ G₂ᶜ ∪ {h | ENNReal.ofReal (Real.exp y) ≤ Y h ^ (deficit θ)⁻¹} := by
    intro h hh
    by_contra hn
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_setOf_eq, not_le] at hn
    obtain ⟨⟨n1, n2⟩, n3⟩ := hn
    have hf : fineSup γ θ (modelProxy γ h) (modelBoundary γ h) ≤ ENNReal.ofReal (C₁ * S * Real.exp (deficit θ * y)) :=
      chain_bound hd hA hC₁ (sG₁ n1) (fun z hz n => (k1 h n1).2 z hz n) (k2 h n2)
    have hc : Y h ≤ ENNReal.ofReal (Real.exp (deficit θ * y)) := by
      have := ENNReal.rpow_le_rpow n3.le hd.le
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hd.ne', ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul] at this
      rwa [mul_comm]
    have hh' : ENNReal.ofReal (C * Real.exp (deficit θ * y)) < 10 * mT γ θ h := hh
    refine absurd hh' (not_lt.2 ?_)
    have e10 : (10 : ℝ≥0∞) = ENNReal.ofReal 10 := by simp
    calc 10 * mT γ θ h ≤ 10 * (ENNReal.ofReal (Real.exp (deficit θ * y)) + ENNReal.ofReal (C₁ * S * Real.exp (deficit θ * y))) :=
          mul_le_mul_right (add_le_add hc hf) _
      _ ≤ _ := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity), e10, ← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := Real.exp_pos (deficit θ * y)
          rw [hC]; nlinarith [mul_nonneg (add_nonneg (add_nonneg hC₁.le hC₂.le) hK0) this.le]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add p1 p2)) p3) |>.trans ?_)
  have hy1 : (1 : ℝ) ≤ 1 + y := by linarith
  have q1 : (1 + y) ^ b₁ ≤ (1 + y) ^ max b₁ b₂ := pow_le_pow_right₀ hy1 (le_max_left _ _)
  have q2 : (1 + y) ^ b₂ ≤ (1 + y) ^ max b₁ b₂ := pow_le_pow_right₀ hy1 (le_max_right _ _)
  have q3 : 1 ≤ (1 + y) ^ max b₁ b₂ := one_le_pow₀ hy1
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  set B := (1 + y) ^ max b₁ b₂
  calc _ ≤ C₁ * B + C₂ * B + K.toReal * B := by
        refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1 hC₁.le) (mul_le_mul_of_nonneg_left q2 hC₂.le)) ?_
        exact le_mul_of_one_le_right hK0 q3
    _ ≤ C * B := by rw [hC]; nlinarith [mul_nonneg hCS (zero_le_one.trans q3)]

/-- **Positivity of the mass.** -/
theorem mass_pos (hloc : U4_2_local_chaos) {γ : ℝ} (hγ : γ ∈ Ioc 0 2) :
    ∀ᵐ h ∂pinnedLaw, ∀ a b : ℝ, a < b → 0 < modelBoundary γ h (Ioo a b) := by
  have hP := P128.pinned_gauss.prob
  have hr := Lib.N2_3R.measurable_restrictField (U := (⊤ : Window)) (V := hWin) (fun _ _ => mem_univ _)
  have hP' : IsProbabilityMeasure (pinnedLaw.map (restrictField hWin)) := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  by_cases h2 : γ = 2
  · subst h2
    filter_upwards [ae_of_ae_map hr.aemeasurable ((hloc.1 hWin univ flat_all).2 _ hP' P128.pinned_edge)] with h hh a b hab
    have : modelBoundary 2 h = boundaryCritical hWin univ (restrictField hWin h) := ite_eq_left rfl
    rw [this]
    exact hh.2 _ isOpen_Ioo (nonempty_Ioo.2 hab) (subset_univ _)
  · have hlt := lt_of_le_of_ne hγ.2 h2
    filter_upwards [ae_of_ae_map hr.aemeasurable ((S03A5.diffuse_support ⟨hγ.1, hlt⟩).2 _ _ _ flat_all P128.pinned_edge)] with h hh a b hab
    have : modelBoundary γ h = boundaryBelow γ univ (restrictField hWin h) := ite_eq_right h2
    rw [this, boundaryBelow, Measure.smul_apply, smul_eq_mul]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) ?_
    exact (hh.2 _ (subset_univ _) isOpen_Ioo (nonempty_Ioo.2 hab)).ne'

theorem box_open' : IsOpen coarseBox :=
  (isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)))

/-- **The first two parts of the slab statement.** -/
theorem model_part (hg : U4_10_grid) (hv : U4_10_visits) (hct : U4_2_coarse_tilt) (hloc : U4_2_local_chaos) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∃ C > 0, ∃ b ≥ 0,
    (∀ γ ∈ Ioc γ₀ (2 : ℝ),
      let A := fun h => 10 * slabMajorant γ θ (modelProxy γ h) (modelBoundary γ h)
      AEMeasurable A pinnedLaw ∧
      (∀ᵐ h ∂pinnedLaw, SlabAccess γ θ (modelProxy γ h) (modelBoundary γ h) (A h)) ∧
      (∀ y ≥ 1, pinnedLaw {h | ENNReal.ofReal (C * Real.exp (deficit θ * y)) < A h} ≤
        ENNReal.ofReal (C * (1 + y) ^ b * Real.exp (-y)))) ∧
    (∀ q > 0, q * deficit θ < 1 → ∃ Cq > 0, ∀ γ ∈ Ioc γ₀ (2 : ℝ), ∫⁻ h, mT γ θ h ^ q ∂pinnedLaw ≤ ENNReal.ofReal Cq) := by
  have hP := P128.pinned_gauss.prob
  have hd := deficit_pos hθ
  obtain ⟨γ₀, hγ₀, C, hC, b, hb, ht⟩ := model_tail hg hv hct hθ
  have mom : ∀ q > 0, q * deficit θ < 1 → ∃ Cq > 0, ∀ γ ∈ Ioc γ₀ (2 : ℝ), ∫⁻ h, mT γ θ h ^ q ∂pinnedLaw ≤ ENNReal.ofReal Cq := by
    intro q hq hqd
    obtain ⟨B, hB, h1⟩ := moment_of_tail (b := (b : ℝ)) hd hC b.cast_nonneg hq hqd
    refine ⟨B, hB, fun γ hγ => ?_⟩
    refine le_trans ?_ (h1 pinnedLaw (fun h => 10 * mT γ θ h) ((model_aem Bx_open Bx_reads γ θ).const_mul _) fun y hy => by
      rw [Real.rpow_natCast]; exact ht γ hγ y hy)
    exact lintegral_mono fun h => ENNReal.rpow_le_rpow (le_mul_of_one_le_left zero_le (by norm_num)) hq.le
  refine ⟨γ₀, hγ₀, C, hC, b, hb, fun γ hγ => ⟨?_, ?_, fun y hy => ?_⟩, mom⟩
  · exact (model_aem box_open' (reads_coarseBox.mono fun z hz => hz.2.2.1) γ θ).const_mul _
  · have hγ0 : 0 < γ := gamma0_spec.1.trans (hγ₀.1.trans hγ.1)
    have hα : 0 ≤ alpha γ θ := by
      unfold alpha S06.beta; have := hθ.1.le; have := gamma0_spec.2.2.1; positivity
    have hm : AEMeasurable (mT γ θ) pinnedLaw := model_aem Bx_open Bx_reads γ θ
    obtain ⟨B, -, h1⟩ := mom ((deficit θ)⁻¹ / 2) (by positivity) (by field_simp; norm_num)
    have h2 := ae_lt_top' (hm.pow_const _) ((h1 γ hγ).trans_lt ENNReal.ofReal_lt_top).ne
    have hp1 : 0 < (deficit θ)⁻¹ / 2 := by positivity
    filter_upwards [h2, (model_facts γ).2, mass_pos hloc ⟨hγ0, hγ.2⟩] with h k1 k2 k3
    refine P120.network_local_ten hα ?_ ?_ (fun a b _ hab _ => k3 a b hab) ((mT_ge γ θ h).trans_lt ((ENNReal.rpow_lt_top_iff_of_pos hp1).1 k1))
    · exact SemiMetric.mono (semiMetric_wdist (P120.semiMetric_of_interior k2.1)) fun z hz => hz.2.2.1
    · exact (measure_mono Ioo_subset_Icc_self).trans_lt ((P88.initial_fin hγ.2 univ (restrictField hWin h)).2 _ isCompact_Icc (subset_univ _))
  · refine (measure_mono fun h hh => ?_).trans (ht γ hγ y hy)
    exact lt_of_lt_of_le hh (mul_le_mul_right (mT_ge γ θ h) _)

end CriticalFK.P129
