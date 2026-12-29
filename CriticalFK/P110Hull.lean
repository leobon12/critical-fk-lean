import CriticalFK.P110Near
import IGBlueprint.Lib.N79_1RingUnique
import InteractingSLE.Foundations.Loewner.YuanShift

/-! P110: the chart of a slightly later Loewner domain, read in the chart of the
present one, is close to the identity on the whole open disk. -/
noncomputable section
open Set Filter Topology Complex Metric
namespace CriticalFK.P110
open IGBlueprint.Lib.N36_3 (diskMob disk_automorphism mem_D_iff)
open QuantumZipper (H fwdHull fwdMapInv)
open QuantumZipper.RS (shiftDrive)

theorem diskMob_lip {a : ℂ} (ha : ‖a‖ < 1) {y w : ℂ} (hy : ‖y‖ < 1) (hw : ‖w‖ < 1) :
    ‖diskMob a y - diskMob a w‖ ≤ 1 / (1 - ‖a‖) ^ 2 * ‖y - w‖ := by
  have hd : ∀ v : ℂ, ‖v‖ < 1 → 1 - (starRingEnd ℂ) a * v ≠ 0 ∧
      1 - ‖a‖ ≤ ‖1 - (starRingEnd ℂ) a * v‖ := fun v hv => by
    refine ⟨IGBlueprint.Lib.N36_3.diskMob_den ha hv.le, ?_⟩
    have h2 := norm_sub_norm_le (1 : ℂ) ((starRingEnd ℂ) a * v)
    rw [norm_one, norm_mul, RCLike.norm_conj] at h2
    nlinarith [norm_nonneg a, norm_nonneg v]
  obtain ⟨h1, h1'⟩ := hd y hy
  obtain ⟨h2, h2'⟩ := hd w hw
  have hp : 0 < 1 - ‖a‖ := by linarith
  have e : diskMob a y - diskMob a w = (1 - (starRingEnd ℂ) a * a) * (y - w) /
      ((1 - (starRingEnd ℂ) a * y) * (1 - (starRingEnd ℂ) a * w)) := by
    rw [diskMob, diskMob, div_sub_div _ _ h1 h2]; congr 1; ring
  rw [e, norm_div, norm_mul, norm_mul, div_le_iff₀ (by positivity)]
  have h3 : ‖1 - (starRingEnd ℂ) a * a‖ ≤ 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.normSq_eq_norm_sq, Real.norm_of_nonneg]
    · nlinarith [norm_nonneg a]
    · nlinarith [norm_nonneg a]
  have h4 : (1 - ‖a‖) ^ 2 ≤ ‖1 - (starRingEnd ℂ) a * y‖ * ‖1 - (starRingEnd ℂ) a * w‖ := by
    rw [sq]; exact mul_le_mul h1' h2' hp.le (norm_nonneg _)
  calc ‖1 - (starRingEnd ℂ) a * a‖ * ‖y - w‖ ≤ 1 * ‖y - w‖ := by gcongr
    _ = 1 / (1 - ‖a‖) ^ 2 * ‖y - w‖ * (1 - ‖a‖) ^ 2 := by field_simp
    _ ≤ _ := by gcongr

/-- A conformal map of the half-plane onto the disk is Lipschitz. -/
theorem lip_of_bij {m : ℂ → ℂ} (hd : DifferentiableOn ℂ m H) (hb : BijOn m H IGBlueprint.D) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ H, ∀ w ∈ H, ‖m z - m w‖ ≤ L * ‖z - w‖ := by
  let c : ℂ → ℂ := fun z => (z - I) / (z + I)
  let k : ℂ → ℂ := fun z => I * (1 + z) / (1 - z)
  have hne : ∀ z ∈ H, z + I ≠ 0 ∧ 1 ≤ ‖z + I‖ := fun z hz => by
    have hz' : 0 < z.im := hz
    have : 1 ≤ ‖z + I‖ := by
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      rw [add_im, I_im]; exact le_trans (by linarith) (le_abs_self _)
    exact ⟨fun h => by rw [h, norm_zero] at this; linarith, this⟩
  have hkc : ∀ z ∈ H, k (c z) = z := fun z hz => by
    have h1 := (hne z hz).1
    have h2 : 1 - (z - I) / (z + I) = 2 * I / (z + I) := by field_simp; ring
    show I * (1 + (z - I) / (z + I)) / (1 - (z - I) / (z + I)) = z
    rw [h2]; field_simp; ring
  have hD : ∀ w ∈ IGBlueprint.D, 1 - w ≠ 0 := fun w hw h => by
    have : w = 1 := (sub_eq_zero.1 h).symm
    have h1 := mem_D_iff.1 hw
    rw [this, norm_one] at h1; exact lt_irrefl _ h1
  have hck : ∀ w ∈ IGBlueprint.D, c (k w) = w := fun w hw => by
    have h1 := hD w hw
    have h2 : I * (1 + w) / (1 - w) + I = 2 * I / (1 - w) := by field_simp; ring
    show (I * (1 + w) / (1 - w) - I) / (I * (1 + w) / (1 - w) + I) = w
    rw [h2]; field_simp; ring
  have hcm : MapsTo c H IGBlueprint.D := fun z hz => by
    have hz' : 0 < z.im := hz
    rw [mem_D_iff, norm_div, div_lt_one (norm_pos_iff.2 (hne z hz).1)]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, I_re, I_im]
    nlinarith
  have hkm : MapsTo k IGBlueprint.D H := fun w hw => by
    show 0 < (I * (1 + w) / (1 - w)).im
    have h1 : 0 < normSq (1 - w) := normSq_pos.2 (hD w hw)
    have h2 : normSq w < 1 := by
      rw [normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) (mem_D_iff.1 hw) two_ne_zero
    rw [normSq_apply] at h2
    have : (I * (1 + w) / (1 - w)).im = (1 - (w.re * w.re + w.im * w.im)) / normSq (1 - w) := by
      rw [div_im]
      simp only [mul_re, mul_im, I_re, I_im, add_re, add_im, one_re, one_im, sub_re, sub_im]
      field_simp; ring
    rw [this]; exact div_pos (by linarith) h1
  have hkd : DifferentiableOn ℂ k IGBlueprint.D := fun w hw =>
    (((differentiableAt_id.const_add 1).const_mul I).div (differentiableAt_id.const_sub 1)
      (hD w hw)).differentiableWithinAt
  have hkb : BijOn k IGBlueprint.D H :=
    ⟨hkm, fun a ha b hb h => by rw [← hck a ha, ← hck b hb, h],
      fun z hz => ⟨c z, hcm hz, hkc z hz⟩⟩
  obtain ⟨a, ha, ha0⟩ := (hb.comp hkb).surjOn (mem_D_iff.2 (by simp) : (0 : ℂ) ∈ IGBlueprint.D)
  obtain ⟨l, hl, hf⟩ := disk_automorphism (hd.comp hkd hkm) (hb.comp hkb) ha ha0
  have hm : ∀ z ∈ H, m z = l * diskMob a (c z) := fun z hz => by
    rw [← hf _ (hcm hz), Function.comp_apply, hkc z hz]
  have ha1 := mem_D_iff.1 ha
  refine ⟨1 / (1 - ‖a‖) ^ 2 * 2, by positivity, fun z hz w hw => ?_⟩
  rw [hm z hz, hm w hw, ← mul_sub, norm_mul, hl, one_mul]
  refine (diskMob_lip ha1 (mem_D_iff.1 (hcm hz)) (mem_D_iff.1 (hcm hw))).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨h1, h1'⟩ := hne z hz
  obtain ⟨h2, h2'⟩ := hne w hw
  have e : c z - c w = 2 * I * (z - w) / ((z + I) * (w + I)) := by
    show (z - I) / (z + I) - (w - I) / (w + I) = _
    rw [div_sub_div _ _ h1 h2]; congr 1; ring
  rw [e, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_two, norm_I, mul_one,
    div_le_iff₀ (by positivity)]
  have : 1 ≤ ‖z + I‖ * ‖w + I‖ := by nlinarith
  nlinarith [norm_nonneg (z - w)]

end CriticalFK.P110
