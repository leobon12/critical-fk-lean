import CriticalFK.P25Cpl
import CriticalFK.S44Defs
import CriticalFK.P201Touch
import CriticalFK.P88Fields
import IGBlueprint.Lib.N4_1Meas

/-! P460: the disk chart of S44 as a chart of P25: `fU hdsk 0` is the field in the disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.BiLip.PortRev (inverse_conformal)
open SupercriticalConformalCovariance.ZBConformal
open scoped ENNReal Classical
namespace CriticalFK.P460
open S44 (toHalf)

theorem toHalf_onto : IsConformalBijection toHalf (points dWin) (points hWin) := by
  have c1 := P88.conf_uncayley
  have e : toHalf = fun w => ((2 : ℝ) : ℂ) * S04.uncayley w := by
    funext w; unfold S44.toHalf S04.uncayley; push_cast; ring
  refine ⟨?_, ?_, ?_, fun z hz => ?_⟩
  · rw [e]; exact c1.diff.const_mul _
  · rw [e]; intro w hw
    have h1 : 0 < (S04.uncayley w).im := c1.maps hw
    show 0 < (((2 : ℝ) : ℂ) * S04.uncayley w).im
    rw [Complex.im_ofReal_mul]; positivity
  · rw [e]; intro a ha b hb hab
    exact c1.inj ha hb (mul_left_cancel₀ (by norm_num) hab)
  · have hz' : 0 < z.im := hz
    have h0 : z + 2 * Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    refine ⟨_, ?_, S44.toHalf_inv h0⟩
    refine P88.mem_disk.2 ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 h0), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith

/-- The inverse of `toHalf`. -/
def dsk : ℂ → ℂ := Function.invFunOn toHalf (points dWin)

theorem hdsk : IsConformalBijection dsk (points hWin) (points dWin) := inverse_conformal toHalf_onto

theorem toHalf_dsk {z : ℂ} (hz : z ∈ H) : toHalf (dsk z) = z :=
  Function.invFunOn_eq (toHalf_onto.2.surjOn hz)

theorem dsk_toHalf {w : ℂ} (hw : w ∈ points dWin) : dsk (toHalf w) = w :=
  toHalf_onto.2.injOn.leftInvOn_invFunOn hw

theorem dsk_mem {z : ℂ} (hz : z ∈ H) : dsk z ∈ points dWin := hdsk.2.mapsTo hz

theorem toHalf_image {D : Set ℂ} (hD : D ⊆ H) : toHalf '' (dsk '' D) = D := by
  rw [image_image]
  exact (image_congr fun z hz => toHalf_dsk (hD hz)).trans (image_id' D)

/-- A test is determined by its integrals. -/
theorem test_ext {U : Window} {χ φ : Test U} (key : ∀ u : ℂ → ℝ, ∫ x, u x * χ x = ∫ x, u x * φ x) :
    χ = φ := by
  have hs := key fun x => χ x - φ x
  have hc : Continuous fun x => χ x - φ x := χ.continuous.sub φ.continuous
  have hcs : HasCompactSupport fun x => χ x - φ x := χ.hasCompactSupport.sub φ.hasCompactSupport
  have i1 : Integrable fun x => (χ x - φ x) * χ x :=
    (hc.mul χ.continuous).integrable_of_hasCompactSupport (hcs.mul_right)
  have i2 : Integrable fun x => (χ x - φ x) * φ x :=
    (hc.mul φ.continuous).integrable_of_hasCompactSupport (hcs.mul_right)
  have h0 : ∫ x, (χ x - φ x) * (χ x - φ x) = 0 := by
    have : ∫ x, ((χ x - φ x) * χ x - (χ x - φ x) * φ x) = 0 := by
      rw [integral_sub i1 i2, hs, sub_self]
    rw [← this]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _)
    ((hc.mul hc).integrable_of_hasCompactSupport hcs.mul_right)).1 h0
  have h2 := (Continuous.ae_eq_iff_eq volume (hc.mul hc) continuous_const).1 h1
  ext z
  have := congrFun h2 z
  exact sub_eq_zero.1 (mul_self_eq_zero.1 this)

theorem pull_rule : ∃ P : Test dWin → HTest,
    (∀ (h : HField) (θ : Test dWin), pullAdd dWin toHalf (fun _ => 0) h θ = h (P θ) + ∫ z, 0 * θ z) ∧
    ∀ (u : ℂ → ℝ) (θ : Test dWin), ∫ y, u y * P θ y = ∫ z, u (toHalf z) * θ z := by
  obtain ⟨P, -, h1, h2, -⟩ := Lib.N4_6FieldCompose.pullAdd_rule toHalf_onto.1 toHalf_onto.2.injOn
    toHalf_onto.2.mapsTo (b := fun _ => 0) continuousOn_const
  exact ⟨P, h1, h2⟩

/-- **The field in the disk** is the one of P25 for the chart `dsk`. -/
theorem fU_eq (h : HField) : P25.fU hdsk 0 h = pullAdd dWin toHalf (fun _ => 0) h := by
  obtain ⟨P, h1, h2⟩ := pull_rule
  apply DFunLike.ext
  intro θ
  rw [h1, P25.fU_apply]
  congr 2
  refine test_ext fun u => ?_
  rw [h2]
  show ∫ x, u x * confPushTest (inverse_conformal hdsk) θ x = _
  rw [integral_mul_confPushTest]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show u _ * θ w = u _ * θ w
  by_cases hw : w ∈ points dWin
  · congr 2
    refine hdsk.2.injOn ?_ (toHalf_onto.2.mapsTo hw) ?_
    · exact Function.invFunOn_mem (hdsk.2.surjOn hw)
    · rw [dsk_toHalf hw]; exact Function.invFunOn_eq (hdsk.2.surjOn hw)
  · rw [θ.zero_on_compl hw]; simp

theorem measurable_pull : Measurable (pullAdd dWin toHalf (fun _ => 0) : HField → Fld dWin) := by
  rw [← funext fU_eq]; exact P25.measurable_fU hdsk 0

end CriticalFK.P460
