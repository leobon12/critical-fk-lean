import CriticalFK.S49Defs
import CriticalFK.P603Renorm
import MoT.S03J1A
import MoT.S03F3

/-! P603, the free field on the punctured disk with free boundary. `halfLat` is the Gaussian field with covariance `latD` (the field exists: it
is the even part of the lateral field of the plane under `z ↦ 1/z̄`). With an independent Brownian motion in `-log|u|` it has the covariance
`kerD z w = -log|z-w| - log|1 - z w̄|`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P603
open MoT MoT.S03F1 MoT.S03F3 CriticalFK.S49

theorem mem_p {u : ℂ} : u ∈ points pWin ↔ 0 < ‖u‖ ∧ ‖u‖ < 1 := by
  have ho : IsOpen (ring 0) := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  show u ∈ interior (ring 0) ↔ _
  rw [ho.interior_eq]; rfl

theorem p_ne {u : ℂ} (h : u ∈ points pWin) : u ≠ 0 := norm_pos_iff.1 (mem_p.1 h).1

theorem p_le_d : pWin ≤ dWin := fun u hu => by
  have h := (mem_p.1 hu).2
  show u ∈ interior D
  rw [mem_interior_iff_mem_nhds]
  exact Metric.isOpen_ball.mem_nhds (by simpa using h)

theorem Ker.mono {U V : Window} (h : V ≤ U) {K : ℂ → ℂ → ℝ} (hK : Ker U K) : Ker V K :=
  ⟨hK.symm, fun φ ψ => by simpa only [asTest_apply h] using hK.int (asTest U φ) (asTest U ψ)⟩

/-- The mixed part of the kernel. -/
def mixK (z w : ℂ) : ℝ := -Real.log ‖1 - z * star w‖

theorem ker_mix : Ker pWin mixK := by
  have h1 := Ker.mono p_le_d ker_kerD
  have h2 := ker_kerC pWin
  refine ⟨fun z w => ?_, fun φ ψ => ?_⟩
  · have a := h1.symm z w
    have b := h2.symm z w
    unfold kerD at a; unfold kerC at b; unfold mixK; linarith
  · refine ((h1.int φ ψ).sub (h2.int φ ψ)).congr (Eventually.of_forall fun p => ?_)
    show kerD p.1 p.2 * φ p.1 * ψ p.2 - kerC p.1 p.2 * φ p.1 * ψ p.2 = mixK p.1 p.2 * φ p.1 * ψ p.2
    unfold kerD kerC mixK; ring

theorem pair_add_ker {U : Window} {K₁ K₂ K : ℂ → ℂ → ℝ} (h1 : Ker U K₁) (h2 : Ker U K₂)
    (h : ∀ᵐ p : ℂ × ℂ ∂volume.prod volume, p.1 ∈ points U → p.2 ∈ points U → K p.1 p.2 = K₁ p.1 p.2 + K₂ p.1 p.2) (φ ψ : Test U) :
    pair K φ ψ = pair K₁ φ ψ + pair K₂ φ ψ := by
  have e : (fun p : ℂ × ℂ => K₁ p.1 p.2 * φ p.1 * ψ p.2 + K₂ p.1 p.2 * φ p.1 * ψ p.2) =ᵐ[volume.prod volume]
      fun p => K p.1 p.2 * φ p.1 * ψ p.2 := by
    filter_upwards [h] with p hp
    by_cases a : p.1 ∈ points U
    · by_cases b : p.2 ∈ points U
      · rw [hp a b]; ring
      · rw [test_off ψ b]; ring
    · rw [test_off φ a]; ring
  have i := ((h1.int φ ψ).add (h2.int φ ψ)).congr e
  rw [pair_prod h1, pair_prod h2, ← integral_add (h1.int φ ψ) (h2.int φ ψ)]
  unfold pair
  rw [← integral_prod _ i]
  exact (integral_congr_ae e).symm

/-! ## The inversion -/

theorem conf_inv : Conf (fun u : ℂ => u⁻¹) pWin ⊤ :=
  ⟨fun _ hu => (differentiableAt_inv (p_ne hu)).differentiableWithinAt, fun _ _ _ _ h => inv_injective h, fun _ _ => trivial⟩

theorem latC_inv {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : z ≠ w) : latC (star z⁻¹) (star w⁻¹) = latC z w := by
  have a := norm_pos_iff.2 hz
  have b := norm_pos_iff.2 hw
  have e1 : ‖star z⁻¹ - star w⁻¹‖ = ‖z - w‖ * (‖z‖⁻¹ * ‖w‖⁻¹) := by
    rw [← star_sub, norm_star, inv_sub_inv hz hw, norm_div, norm_mul, norm_sub_rev, div_eq_mul_inv, mul_inv]
  have e2 : max ‖star z⁻¹‖ ‖star w⁻¹‖ = max ‖z‖ ‖w‖ * (‖z‖⁻¹ * ‖w‖⁻¹) := by
    rw [norm_star, norm_star, norm_inv, norm_inv]
    rcases le_total ‖z‖ ‖w‖ with h | h
    · rw [max_eq_left (inv_anti₀ a h), max_eq_right h]; field_simp
    · rw [max_eq_right (inv_anti₀ b h), max_eq_left h]; field_simp
  have c : (‖z‖⁻¹ * ‖w‖⁻¹) ≠ 0 := by positivity
  unfold latC
  rw [e1, e2, Real.log_mul (norm_ne_zero_iff.2 (sub_ne_zero.2 h)) c, Real.log_mul (lt_max_of_lt_left a).ne' c]
  ring

theorem latC_mix {z w : ℂ} (hz : z ∈ points pWin) (hw : w ∈ points pWin) : latC z (star w⁻¹) = mixK z w := by
  have a := mem_p.1 hz
  have b := mem_p.1 hw
  have hw' : star w ≠ 0 := star_ne_zero.2 (p_ne hw)
  have e1 : ‖z - star w⁻¹‖ = ‖1 - z * star w‖ * ‖w‖⁻¹ := by
    rw [← norm_star w, ← norm_inv, ← norm_mul, ← norm_neg (z - star w⁻¹)]
    congr 1
    rw [star_inv₀, sub_mul, mul_assoc, mul_inv_cancel₀ hw']; ring
  have e2 : max ‖z‖ ‖star w⁻¹‖ = ‖w‖⁻¹ := by
    rw [norm_star, norm_inv]
    exact max_eq_right (a.2.le.trans (one_le_inv_iff₀.2 ⟨b.1, b.2.le⟩))
  have h1 : 1 - z * star w ≠ 0 := by
    intro h
    have : ‖z * star w‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, norm_star] at this
    nlinarith [a.1, a.2, b.1, b.2]
  unfold latC mixK
  rw [e1, e2, Real.log_mul (norm_ne_zero_iff.2 h1) (inv_ne_zero b.1.ne')]
  ring

/-! ## The lateral field -/

theorem latC_star (z w : ℂ) : latC (star z) (star w) = latC z w := by
  unfold latC; rw [← star_sub, norm_star, norm_star, norm_star]

theorem ae_offdiag : ∀ᵐ p : ℂ × ℂ ∂volume.prod volume, p.1 ≠ p.2 := by
  have h : MeasurableSet {p : ℂ × ℂ | p.1 ≠ p.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  refine (Measure.ae_prod_iff_ae_ae h).2 (Eventually.of_forall fun z => ?_)
  filter_upwards [Measure.ae_ne volume z] with w hw using hw.symm

theorem star_top : MapsTo star (points (⊤ : Window)) (points (⊤ : Window)) := fun z _ => mem_univ (star z)

/-- The even part of a field of the plane under `z ↦ 1/z̄`. -/
def foldP (Y : PlaneField) : PField := (√2)⁻¹ • (restrictField pWin Y + comp pWin (fun u => u⁻¹) (conjFld ⊤ Y))

theorem gauss_foldP : IsGauss pWin latD (gaussField ⊤ latC) foldP := by
  have hL : IsGaussField ⊤ latC (gaussField ⊤ latC) := by
    have : ∃ P, IsGaussField ⊤ latC P := latC_exists
    unfold gaussField; rw [dite_eq_left this]; exact this.choose_spec
  have H := isGauss_id.2 hL
  have hK := MoT.S03J1.ker_latC (⊤ : Window)
  -- the test which is read
  have key : ∀ φ : Test pWin, ∃ χ : Test ⊤, (∀ Y, foldP Y φ = Y χ) ∧ pair latC χ χ = pair latD φ φ := by
    intro φ
    obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push conf_inv.diff conf_inv.inj conf_inv.maps φ
    set φ₁ := asTest (⊤ : Window) φ with h1
    set φ₂ := asTest (⊤ : Window) fun z => ψ (star z) with h2
    have e1 : ∀ z, φ₁ z = φ z := asTest_apply le_top φ
    have e2 : ∀ z, φ₂ z = ψ (star z) := exists_flip star_top le_rfl ψ
    refine ⟨(√2)⁻¹ • (φ₁ + φ₂), fun Y => ?_, ?_⟩
    · have a1 : comp pWin (fun u => u⁻¹) (conjFld ⊤ Y) φ = Y φ₂ := by
        unfold comp
        rw [hψ.apply conf_inv.diff conf_inv.inj conf_inv.maps continuousOn_const, conjFld_eval star_top le_rfl]
        simp [h2]
      have a2 : restrictField pWin Y φ = Y φ₁ := restrict_eval le_top Y φ
      rw [map_smul, map_add, ← a1, ← a2]; rfl
    · have hp := fun g : ℂ → ℝ => hψ.integral conf_inv.diff conf_inv.inj conf_inv.maps g
      have p1 : pair latC φ₁ φ₁ = pair latC φ φ := by unfold pair; simp only [e1]
      have p2 : pair latC φ₂ φ₂ = pair latC φ φ := by
        have b1 : pair latC φ₂ φ₂ = ∫ z, ∫ w, latC z w * ψ z * ψ w := by
          unfold pair
          simp only [e2]
          rw [← integral_star]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [star_star]
          rw [← integral_star]
          simp only [star_star, latC_star]
        have b2 : ∀ z, ∫ w, latC z w * ψ z * ψ w = (∫ w, latC z w⁻¹ * φ w) * ψ z := fun z => by
          rw [hp fun w => latC z w * ψ z, ← integral_mul_const]
          exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
        rw [b1]
        simp only [b2]
        rw [hp fun z => ∫ w, latC z w⁻¹ * φ w]
        unfold pair
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only
        rw [← integral_mul_const]
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume z] with w hw
        by_cases hz : z ∈ points pWin
        · by_cases hw' : w ∈ points pWin
          · have := latC_inv (p_ne hz) (p_ne hw') hw.symm
            rw [latC_star] at this
            rw [this]; ring
          · rw [test_off φ hw']; ring
        · rw [test_off φ hz]; ring
      have p3 : pair latC φ₁ φ₂ = pair mixK φ φ := by
        have b1 : ∀ z, ∫ w, latC z w * φ₁ z * φ₂ w = ∫ w, latC z (star w⁻¹) * φ z * φ w := fun z => by
          simp only [e1, e2]
          rw [← integral_star]
          simp only [star_star]
          rw [hp fun w => latC z (star w) * φ z]
        unfold pair
        simp only [b1]
        refine integral_congr_ae (Eventually.of_forall fun z => integral_congr_ae (Eventually.of_forall fun w => ?_))
        simp only
        by_cases hz : z ∈ points pWin
        · by_cases hw' : w ∈ points pWin
          · rw [latC_mix hz hw']
          · rw [test_off φ hw']; ring
        · rw [test_off φ hz]; ring
      have p4 : pair latD φ φ = pair latC φ φ + pair mixK φ φ := by
        refine pair_add_ker (Ker.mono le_top hK) ker_mix (Eventually.of_forall fun p _ _ => ?_) φ φ
        unfold latD latC mixK; ring
      rw [pair_smul_smul hK, pair_add_add hK, p1, p2, p3, p4, inv_pow, Real.sq_sqrt zero_le_two]
      ring
  have mf : Measurable foldP := by
    refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    obtain ⟨χ, h, -⟩ := key φ
    simp only [h]
    exact measurable_eval χ
  refine ⟨inferInstance, mf.aemeasurable, fun φ => ?_⟩
  obtain ⟨χ, h, h'⟩ := key φ
  simp only [h]
  rw [← h']
  exact H.char χ

theorem gauss_halfLat : IsGaussField pWin latD halfLat := isGaussField_of_exists gauss_foldP

end CriticalFK.P603
