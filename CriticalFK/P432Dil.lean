import CriticalFK.P432Pal
import CriticalFK.P430Marks

/-! P432, part 16: the surfaces `moveStart` and `viewFrom` do not see dilations of the field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.P291 (Nice cr bank_atom bank_full bank_apply len_bank)
open CriticalFK.S41 (len bank pointAt moveStart viewFrom)
open CriticalFK.P430 (q level)
open scoped ENNReal NNReal Classical Pointwise

namespace CriticalFK.P432

theorem pointAt_dil {h : HField} (H : Nice h) (s : Side) (b : ℝ) {a : ℝ} (ha : 0 < a) :
    pointAt 2 s b (chg 2 hWin (mulChart (a : ℂ)) h) = a⁻¹ * pointAt 2 s b h := by
  rw [P430.pointAt_eq, P430.pointAt_eq]
  have e : level (bank 2 (chg 2 hWin (mulChart (a : ℂ)) h) s) b = a⁻¹ • level (bank 2 h s) b := by
    ext x
    rw [mem_inv_smul_set_iff₀ ha.ne', smul_eq_mul]
    show 0 < x ∧ _ ≤ _ ↔ 0 < a * x ∧ _ ≤ _
    rw [bank_dil H s ha (fun y hy => hy.1) measurableSet_Ioc, image_mul_left_Ioc ha, mul_zero]
    exact and_congr_left fun _ => (mul_pos_iff_of_pos_left ha).symm
  have h2 : q (bank 2 (chg 2 hWin (mulChart (a : ℂ)) h) s) b = a⁻¹ * q (bank 2 h s) b := by
    unfold q
    rw [e, Real.sInf_smul_of_nonneg (inv_pos.2 ha).le, smul_eq_mul]
  rw [h2]; ring

/-- `moveStart` of a dilated field is a dilation of `moveStart`. -/
theorem start_dil {h : HField} (H : Nice h) (s : Side) (b : ℝ) {a : ℝ} (ha : 0 < a) :
    moveStart 2 s b (chg 2 hWin (mulChart (a : ℂ)) h) = chg 2 hWin (mulChart (a : ℂ)) (moveStart 2 s b h) := by
  have hc : ∀ p : ℝ, Conf (fun z : ℂ => z + (p : ℂ)) hWin hWin := fun p =>
    ⟨by fun_prop, fun a _ b _ h => add_right_cancel h, fun z hz => by
      show 0 < (z + (p : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz⟩
  unfold moveStart
  rw [pointAt_dil H s b ha, chg_comp 2 (P430.conf_dil ha) (hc _), chg_comp 2 (hc _) (P430.conf_dil ha)]
  refine congrFun (congrArg _ (funext fun z => ?_)) h
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  show (a : ℂ) * (z + ((a⁻¹ * pointAt 2 s b h : ℝ) : ℂ)) = (a : ℂ) * z + _
  push_cast
  field_simp

theorem start_bead {h : HField} (H : Nice h) (s : Side) (b : ℝ) {a : ℝ} (ha : 0 < a) :
    Bead.of 2 (moveStart 2 s b (chg 2 hWin (mulChart (a : ℂ)) h)) = Bead.of 2 (moveStart 2 s b h) := by
  rw [start_dil H s b ha]
  exact P430.bead_dil ha _

theorem conf_view {p : ℝ} (hp : p < 0) : Conf (fun z : ℂ => (p : ℂ) * (1 + z⁻¹)) hWin hWin := by
  have h0 : ∀ z ∈ (hWin : Set ℂ), z ≠ 0 := fun z hz e => by
    have h1 : 0 < z.im := hz
    rw [e] at h1; simp at h1
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne
  refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, fun z hz => ?_⟩
  · exact ((differentiableAt_const _).mul ((differentiableAt_const _).add (differentiableAt_inv (h0 z hz)))).differentiableWithinAt
  · exact inv_injective (add_left_cancel (mul_left_cancel₀ hp' e))
  · have h1 : 0 < z.im := hz
    show 0 < ((p : ℂ) * (1 + z⁻¹)).im
    rw [Complex.im_ofReal_mul, Complex.add_im, Complex.one_im, zero_add, Complex.inv_im]
    have h2 : 0 < Complex.normSq z := Complex.normSq_pos.2 (h0 z hz)
    exact mul_pos_of_neg_of_neg hp (div_neg_of_neg_of_pos (neg_lt_zero.2 h1) h2)

/-- `viewFrom` does not see dilations at all. -/
theorem view_dil {h : HField} (H : Nice h) {b : ℝ} (hb : pointAt 2 .left b h < 0) {a : ℝ} (ha : 0 < a) :
    viewFrom 2 b (chg 2 hWin (mulChart (a : ℂ)) h) = viewFrom 2 b h := by
  unfold viewFrom
  have hq : a⁻¹ * pointAt 2 .left b h < 0 := mul_neg_of_pos_of_neg (inv_pos.2 ha) hb
  rw [pointAt_dil H .left b ha, chg_comp 2 (P430.conf_dil ha) (conf_view hq)]
  refine congrFun (congrArg _ (funext fun z => ?_)) h
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  show (a : ℂ) * (((a⁻¹ * pointAt 2 .left b h : ℝ) : ℂ) * (1 + z⁻¹)) = _
  push_cast
  field_simp

end CriticalFK.P432
