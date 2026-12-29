import CriticalFK.P95Pin
import CriticalFK.P98Lateral
import MoT.S06P3B
import MoT.S03A6BA
import MoT.S03A4
import MoT.S03A2M

/-! P98: the plane field pinned at radius four, seen on the half-plane and at a quarter of the scale,
is the field pinned on the unit semicircle. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03F1 MoT.Sk03
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P98

theorem pinned_gauss : IsGauss ⊤ S04.pinnedKernel S04.pinnedLaw id := by
  have hh : IsFree ⊤ kerC S01.wholePlaneLaw id :=
    (free_plane_iff measurable_id).2 P40.wholePlaneLaw_normalized.1
  obtain ⟨-, X, hX, hg⟩ := free_pin .plane P95.circ4_isPin hh
  have he := hg.even P95.star_top le_rfl P95.ker_pin4 P95.pin4_star
  rw [← P95.pinnedKernel_eq] at he
  exact S03F3.gauss_self ⟨_, isGaussField_of_exists he⟩

theorem posLog_quarter (z : ℂ) : Real.posLog ‖S03A6B.dil (1 / 4) z‖ = Real.log (max 4 ‖z‖) - Real.log 4 := by
  rw [S03A6B.norm_dil (by norm_num), Real.posLog_eq_log_max_one (by positivity),
    ← Real.log_div (by positivity) (by norm_num)]
  congr 1
  rcases le_total 4 ‖z‖ with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h, max_eq_left (by linarith)]; norm_num

theorem kerH_quarter {z w : ℂ} (hz : z ∈ points hWin) (hw : w ∈ points hWin) (hzw : z ≠ w) :
    kerH (S03A6B.dil (1 / 4) z) (S03A6B.dil (1 / 4) w) = kerH z w + 2 * Real.log 4 := by
  have h1 : ‖z - w‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hzw)
  have h2 : ‖z - star w‖ ≠ 0 := by
    refine norm_ne_zero_iff.2 fun h => ?_
    have h3 := congrArg Complex.im h
    have h4 : 0 < z.im := S03F1.mem_half.1 hz
    have h5 : 0 < w.im := S03F1.mem_half.1 hw
    simp at h3
    linarith
  have e1 : S03A6B.dil (1 / 4) z - S03A6B.dil (1 / 4) w = S03A6B.dil (1 / 4) (z - w) := by
    unfold S03A6B.dil; ring
  have e2 : S03A6B.dil (1 / 4) z - star (S03A6B.dil (1 / 4) w) = S03A6B.dil (1 / 4) (z - star w) := by
    have : star (S03A6B.dil (1 / 4) w) = S03A6B.dil (1 / 4) (star w) := by
      unfold S03A6B.dil; rw [star_mul']; congr 1; exact Complex.conj_ofReal _
    rw [this]; unfold S03A6B.dil; ring
  have h4 : Real.log (1 / 4) = -Real.log 4 := by rw [one_div, Real.log_inv]
  rw [kerH_eq, kerH_eq]
  unfold kerC
  rw [e1, e2, S03A6B.norm_dil (by norm_num), S03A6B.norm_dil (by norm_num),
    Real.log_mul (by norm_num) h1, Real.log_mul (by norm_num) h2, h4]
  ring

theorem pinned_quarter : S04.pinnedLaw.map (restrictField hWin) =
    freeLaw.map (S03F1.comp hWin (S03A6B.dil (1 / 4))) := by
  have h1 := (pinned_gauss.restrict (V := hWin) le_top).map_eq
  have h2 := (S06P3.gauss_chart (K' := S04.pinnedKernel) (S03A6B.conf_half (a := 1 / 4) (by norm_num)) (fun z hz w hw hzw => ?_)
    (S03S2.free_pinned .half semi_pin.1).1).map_eq
  · exact h1.trans h2.symm
  · rw [semi_pin.2, kerH_quarter hz hw hzw, posLog_quarter, posLog_quarter]
    unfold S04.pinnedKernel
    ring

theorem free_area_good {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ Y ∂freeLaw, AreaGood γ Y :=
  (A2a_of hγ (S03S2.loc_pinned .half semi_pin.1)).mono fun _ h => h.1

/-- Without the logarithmic correction a contraction makes the mass larger. -/
theorem comp_ge {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {h : HField} (H : AreaGood γ h)
    {A : Set ℂ} (hA : MeasurableSet A) (hAp : A ⊆ points hWin) :
    qArea γ h A ≤ qArea γ (S03F1.comp hWin (S03A6B.dil a) h) (S03A6B.dil a ⁻¹' A) := by
  have hc := S03A6B.conf_half ha
  have hm : Measurable (S03A6B.dil a) := measurable_const.mul measurable_id
  obtain ⟨h1, h2⟩ := S03A4.area_chart hγ H hc
  have hcor : ∀ z, MoT.corr γ (S03A6B.dil a) z = Q γ * Real.log a := fun z => by
    unfold MoT.corr; rw [S03A6B.deriv_dil, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have e : S03F1.comp hWin (S03A6B.dil a) h =
      chg γ hWin (S03A6B.dil a) h + regular hWin fun _ => -(Q γ * Real.log a) := by
    rw [S03S2.chg_eq γ hc, S03S2.reg_congr (f := MoT.corr γ (S03A6B.dil a)) (g := fun _ => Q γ * Real.log a)
      fun z _ => hcor z, S03S2.reg_neg (S03S2.loc_cont continuousOn_const), add_neg_cancel_right]
  have h3 := (S03A2M.area_add hγ h1 (u := fun _ => -(Q γ * Real.log a)) continuousOn_const).2
  have h5 : S03A6B.dil a '' (S03A6B.dil a ⁻¹' A ∩ points hWin) = A := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw.1
    · intro hz
      have e1 : S03A6B.dil a (S03A6B.dil a⁻¹ z) = z := by
        unfold S03A6B.dil
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
      exact ⟨S03A6B.dil a⁻¹ z, ⟨by rw [mem_preimage, e1]; exact hz,
        (S03A6B.conf_half (inv_pos.2 ha)).maps (hAp hz)⟩, e1⟩
  have hQ : 0 ≤ γ * -(Q γ * Real.log a) := by
    have h6 : 0 ≤ Q γ := by unfold Q QuantumZipper.Qc; have := hγ.1; positivity
    have h7 := Real.log_nonpos ha.le ha1
    have := mul_nonneg hγ.1.le (mul_nonneg h6 (neg_nonneg.2 h7))
    linarith
  calc qArea γ h A = qArea γ (chg γ hWin (S03A6B.dil a) h) (S03A6B.dil a ⁻¹' A ∩ points hWin) := by
        rw [h2 _ inter_subset_right ((hm hA).inter hWin.isOpen.measurableSet), h5]
    _ ≤ qArea γ (chg γ hWin (S03A6B.dil a) h) (S03A6B.dil a ⁻¹' A) := measure_mono inter_subset_left
    _ ≤ _ := by
        rw [e, h3, withDensity_const, Measure.smul_apply, smul_eq_mul]
        exact le_mul_of_one_le_left bot_le (ENNReal.one_le_ofReal.2 (Real.one_le_exp hQ))

end CriticalFK.P98
