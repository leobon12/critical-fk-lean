import CriticalFK.P210LayMap
import CriticalFK.P210All
import CriticalFK.P214Cov
import IGBlueprint.Lib.N4_6FieldCompose

/-! P210 (Lemma 6.5): the conditional characteristic function of the field given the layer of a tree is the one of
the half-plane given the cells of the tree. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib CriticalFK.S10
open IGBlueprint.Lib.N4_5K (gCF)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.Reversal (inverse_conformal confPushTest_inverse_eq_confPullFun)

variable {U : Window} (hU : IsJordanWindow U) (c : ℝ) (e : Ends U)

/-- A test of the domain in the half-plane. -/
def psh {U : Window} (hU : IsJordanWindow U) (e : Ends U) (φ : Test U) : HTest := confPushTest (U := U) (V := hWin) (inverse_conformal (U := hWin) (V := U) (fe_conf hU e)) φ

theorem psh_at (φ : Test U) {v : ℂ} (hv : v ∈ H) : psh hU e φ v = ‖deriv (localCoord (Fe e)) v‖ ^ 2 * φ (localCoord (Fe e) v) := by
  unfold psh
  rw [confPushTest_inverse_eq_confPullFun (U := hWin) (V := U) (fe_conf hU e) φ]
  exact indicator_of_mem (s := (hWin : Set ℂ)) hv _

theorem test_zero {W : Window} (φ : Test W) {x : ℂ} (hx : x ∉ points W) : φ x = 0 :=
  by_contra fun h => hx (φ.tsupport_subset (subset_tsupport _ h))

/-- The rule for the field of a pair, and the change of variables. -/
theorem psh_rule (φ : Test U) : (∀ h : Fld U, h φ = pe c (h, e) (psh hU e φ) + c * heightGap * ∫ v, psh hU e φ v) ∧
    ∀ a : ℂ → ℝ, ∫ y, a y * φ y = ∫ v, a (localCoord (Fe e) v) * psh hU e φ v := by
  have hf := fe_conf hU e
  obtain ⟨P, h1, h2, h3, h4⟩ := N4_6FieldCompose.pullAdd_rule (b := fun _ => -(c * heightGap)) hf.1 hf.2.injOn hf.2.mapsTo continuousOn_const
  have key : P (psh hU e φ) = φ := by
    ext y
    by_cases hy : y ∈ points U
    · obtain ⟨v, hv, rfl⟩ := hf.2.surjOn hy
      have h5 := h4 (psh hU e φ) v hv
      rw [psh_at hU e φ hv, mul_comm] at h5
      have h6 : ‖deriv (localCoord (Fe e)) v‖ ^ 2 ≠ 0 :=
        pow_ne_zero _ (norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn hWin.isOpen hf.1 hf.2.injOn hv))
      exact mul_left_cancel₀ h6 h5
    · rw [test_zero _ hy, test_zero _ hy]
  constructor
  · intro h
    have h5 : pe c (h, e) (psh hU e φ) = _ := h2 h (psh hU e φ)
    rw [h5, key, integral_const_mul]; ring
  · intro a
    have h5 := h3 a (psh hU e φ)
    rwa [key] at h5

theorem mlim_int {z : Cvs} (hz : z ∈ SA) (Φ : HTest) : Integrable fun v => mlim z v * Φ v := by
  have hΦ : Integrable Φ := Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport
  have hm : Measurable (mlim z) := by
    have h1 : Measurable fun v => mlS (z, v) := measurable_mlS.comp measurable_prodMk_left
    have h2 : (fun v => mlS (z, v)) = mlim z := funext fun v => by unfold mlS; exact ite_eq_left hz
    rwa [h2] at h1
  refine hΦ.bdd_mul (c := lam 4) hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have hl := Ty.lam_pos
  by_cases hv : v ∈ cls z
  · rcases two_values (SA_fine hz) hv with h | h <;> rw [h, Real.norm_eq_abs]
    · rw [abs_neg, abs_of_pos hl]
    · rw [abs_of_pos hl]
  · rw [mlim_off hv, norm_zero]; exact hl.le

/-- **The characteristic function given the layer.** -/
theorem cf_lay {z : Cvs} (hz : z ∈ SA) (ht : Thin z) (φ : Test U) :
    P214.cf U φ (lay c (e, z)) = Complex.exp (Complex.I * ((c * heightGap * ∫ v, psh hU e φ v : ℝ) : ℂ)) *
      gCF (win (cls z)) (mlim z) (psh hU e φ) := by
  have hF := SA_fine hz
  set ψ := psh hU e φ with hψ
  have h1 : ∫ y, layerMean U (lay c (e, z)) y * φ y = c * heightGap * (∫ v, ψ v) + ∫ v, mlim z v * ψ v := by
    have hψi : Integrable ψ := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
    rw [(psh_rule hU c e φ).2, ← integral_const_mul, ← integral_add (hψi.const_mul _) (mlim_int hz ψ)]
    refine integral_congr_ae ((ae_cls ht).mono fun v hv => ?_)
    show layerMean U (lay c (e, z)) (localCoord (Fe e) v) * ψ v = c * heightGap * ψ v + mlim z v * ψ v
    by_cases hvH : v ∈ H
    · rw [lay_mean hU c e hz (mem_image_of_mem _ (hv hvH)), ge_fe hU e hvH]; ring
    · rw [test_zero ψ hvH]; ring
  have h2 : greenCov (points U \ (lay c (e, z)).trace) φ φ = greenCov (cls z) ψ ψ := by
    have ho : points U \ (lay c (e, z)).trace = wn e z := lay_off hU c e hz
    rw [ho]
    refine (N4_1.greenCov_subdomain_transport (U := U) (V := hWin) (inverse_conformal (U := hWin) (V := U) (fe_conf hU e))
      (D := wn e z) (E := cls z) (wn_sub hU e hF) (wn_open hU e hF) (isOpen_cls hF) ?_ φ φ).symm
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ge_cls hU e hz hx
    · exact fun hv => ⟨_, mem_image_of_mem _ hv, ge_fe hU e (cls_sub hF hv)⟩
  unfold P214.cf charGaussian gCF
  rw [h1, h2, ← Complex.exp_add]
  have h3 : QuantumZipper.zeroGFFTestCov (win (cls z)) ψ ψ = greenCov (cls z) ψ ψ := by
    rw [show ((win (cls z) : Window) : Set ℂ) = cls z from (isOpen_cls hF).interior_eq]
  rw [h3]
  congr 1
  push_cast
  ring

end CriticalFK.P210
