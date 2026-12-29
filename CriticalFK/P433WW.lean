import CriticalFK.P433Ref
import CriticalFK.P433Xn

/-! P433, part Y: the weight of the main term is bounded below. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB MoT.S24N9A
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P433

variable {η a : ℝ}

/-- The bound by all moments, off the disk. -/
def Cpl.V1 (c : Cpl) (q₀ η : ℝ) (y : Om) : ℝ≥0∞ := VV q₀ (c.X η (1 / η) y) 1 (c.N η (1 / η) y) 1 (ED (c.D (c.O y)))

theorem Cpl.mV1 (c : Cpl) (q₀ η : ℝ) : Measurable (c.V1 q₀ η) := by
  have mD : Measurable fun y => ED (c.D (c.O y)) := by
    have m : Measurable fun y => c.D (c.O y) := c.mD.comp c.mO
    exact m.exp.ennreal_ofReal.add m.neg.exp.ennreal_ofReal
  have m1 := c.mX (η := η) (a := 1 / η)
  have m2 := c.mN (η := η) (a := 1 / η)
  exact ((((((measurable_const.add (m1.pow_const _)).add (m1.pow_const _)).add mD).add (m2.pow_const _)).add measurable_const).add measurable_const)

theorem Cpl.v1_mom (c : Cpl) : ∃ (q₀ g : ℝ) (C : ℝ≥0∞), 0 < q₀ ∧ q₀ ≤ 1 / 8 ∧ g ∈ Ico (3 / 2 : ℝ) 2 ∧ C < ⊤ ∧ ∀ η ∈ Ioo g 2, ∫⁻ y, c.V1 q₀ η y ∂P1 ≤ C := by
  obtain ⟨q₀, g₀, C₀, hq, hq1, hg₀, hC₀, h0⟩ := c.vmom
  refine ⟨q₀, g₀, C₀ + 2, hq, hq1, hg₀, ENNReal.add_lt_top.2 ⟨hC₀, by norm_num⟩, fun η hη => ?_⟩
  have hη0 : η ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hg₀.1, hη.1], hη.2⟩
  obtain ⟨H⟩ := exists_hlf (dDr_pos hη0)
  have m2 : MeasurePreserving (Prod.snd : TwoSided × Om → Om) QQ P1 := measurePreserving_snd
  have hQ : IsProbabilityMeasure QQ := by unfold QQ; infer_instance
  calc ∫⁻ y, c.V1 q₀ η y ∂P1 = ∫⁻ r, c.V1 q₀ η r.2 ∂QQ := (m2.lintegral_comp (c.mV1 q₀ η)).symm
    _ ≤ ∫⁻ r, (c.V H q₀ (1 / η) 1 1 1 c.Y r + 2) ∂QQ := lintegral_mono fun r => by
        show VV _ _ _ _ _ _ ≤ VV _ _ _ _ _ _ + 2
        unfold VV
        rw [ENNReal.one_rpow, ENNReal.one_rpow]
        generalize 1 + c.X η (1 / η) r.2 ^ (-2 : ℝ) + c.X η (1 / η) r.2 ^ q₀ + ED (c.D (c.O r.2)) + c.N η (1 / η) r.2 ^ q₀ = A
        rw [add_assoc A, one_add_one_eq_two, add_assoc A, add_assoc A]
        gcongr
        exact le_add_self
    _ = ∫⁻ r, c.V H q₀ (1 / η) 1 1 1 c.Y r ∂QQ + 2 := by rw [lintegral_add_right _ measurable_const]; simp
    _ ≤ _ := by gcongr; exact h0 η hη H 1 1 1 c.Y c.mY c.lawY

/-- **The weight is bounded below.** -/
theorem Cpl.ww_low (c : Cpl) : ∃ (g : ℝ) (w : ℝ≥0∞), g ∈ Ico (3 / 2 : ℝ) 2 ∧ 0 < w ∧ w ≠ ⊤ ∧ ∀ η ∈ Ioo g 2, w ≤ c.WW η (1 / η) := by
  obtain ⟨q₀, g, C, hq, hq1, hg, hC, h⟩ := c.v1_mom
  let q := q₀ / 18
  have hq' : 0 < q := by positivity
  let K : ℝ≥0∞ := 3 * ENNReal.ofReal (3 * Real.exp 3) * C + 1
  have hK : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hC.ne, ENNReal.one_ne_top⟩
  have hK0 : K ≠ 0 := (lt_of_lt_of_le one_pos le_add_self).ne'
  let L : ℝ≥0∞ := (2 * K) ^ q⁻¹
  have h2K : 2 * K ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hK
  have h2K0 : 2 * K ≠ 0 := mul_ne_zero (by norm_num) hK0
  have hL : L ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_pos.2 hq').le h2K
  have hL0 : L ≠ 0 := by simp only [L, ne_eq, ENNReal.rpow_eq_zero_iff, h2K0, h2K, false_and, or_self, not_false_eq_true]
  have hLq : L ^ (-q) * K ≤ 1 / 2 := by
    have e : L ^ (-q) = (2 * K)⁻¹ := by
      rw [ENNReal.rpow_neg, ← ENNReal.rpow_mul, inv_mul_cancel₀ hq'.ne', ENNReal.rpow_one]
    rw [e, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc, ENNReal.inv_mul_cancel hK0 hK, mul_one, one_div]
  refine ⟨g, (2 * L)⁻¹, hg, ENNReal.inv_pos.2 (ENNReal.mul_ne_top (by norm_num) hL), ENNReal.inv_ne_top.2 (mul_ne_zero (by norm_num) hL0), fun η hη => ?_⟩
  have h32 : η ∈ Ioo (3 / 2 : ℝ) 2 := ⟨hg.1.trans_lt hη.1, hη.2⟩
  have hη0 : η ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [h32.1], hη.2⟩
  have ha0 : 0 < 1 / η := by linarith [(a_mem h32).1]
  have hd := dDr_mem h32
  have hd0 := dDr_pos hη0
  have hs := s_mem h32
  let A : Om → ℝ≥0∞ := fun y => c.X η (1 / η) y ^ (2 * (1 / η) / η - 1) * ENNReal.ofReal (Real.exp (dDr η * c.xi η (1 / η) y))
  have mA : Measurable A := (c.mX.pow_const _).mul (c.mxi.const_mul _).exp.ennreal_ofReal
  have key : ∀ᵐ y ∂P1, A y ^ (-q) ≤ 3 * ENNReal.ofReal (3 * Real.exp 3) * c.V1 q₀ η y := (c.ae_X hη0 ha0).mono fun y hy => by
    set X := c.X η (1 / η) y
    let p := 2 * dDr η * q / η
    have hp : 0 < p := by have := hη0.1; positivity
    have hp1 : p ≤ 2 * q := by
      show 2 * dDr η * q / η ≤ 2 * q
      rw [div_le_iff₀ hη0.1]; nlinarith [hd.2, h32.1]
    have e1 : ENNReal.ofReal (Real.exp (dDr η * c.xi η (1 / η) y)) ^ (-q) = (c.Z η (1 / η) y) ^ (-p) := by
      unfold Cpl.Z
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_mul]
      congr 2
      show dDr η * c.xi η (1 / η) y * -q = η / 2 * c.xi η (1 / η) y * -(2 * dDr η * q / η)
      have := hη0.1.ne'; field_simp
    have e0 : A y ^ (-q) = X ^ (-(2 * (1 / η) / η - 1) * q) * 1 * (c.Z η (1 / η) y) ^ (-p) := by
      show (X ^ (2 * (1 / η) / η - 1) * _) ^ (-q) = _
      rw [mul_comm, inv_split (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top hq', e1, ← ENNReal.rpow_mul, mul_one, mul_comm]
      congr 2; ring
    have E3 : 1 ≤ ENNReal.ofReal (3 * Real.exp 3) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [Real.one_le_exp (show (0 : ℝ) ≤ 3 by norm_num)])
    rw [e0]
    refine (mul3 _ _ _).trans ?_
    have t1 : (X ^ (-(2 * (1 / η) / η - 1) * q)) ^ (3 : ℝ) ≤ ENNReal.ofReal (3 * Real.exp 3) * c.V1 q₀ η y := by
      rw [← ENNReal.rpow_mul]
      refine ((rpow_small (q := q₀) (by have := mul_nonneg hs.1 hq'.le; linarith) ?_).trans ?_).trans (le_mul_of_one_le_left' E3)
      · show -(2 * (1 / η) / η - 1) * (q₀ / 18) * 3 ≤ q₀
        nlinarith [hs.2, hs.1]
      · refine le_trans ?_ (VV_mem.2.1 : _ ≤ c.V1 q₀ η y)
        rw [add_right_comm]; exact le_self_add
    have t2 : (1 : ℝ≥0∞) ^ (3 : ℝ) ≤ ENNReal.ofReal (3 * Real.exp 3) * c.V1 q₀ η y := by
      rw [ENNReal.one_rpow]; exact (VV_mem.1 : _ ≤ c.V1 q₀ η y).trans (le_mul_of_one_le_left' E3)
    have t3 : ((c.Z η (1 / η) y) ^ (-p)) ^ (3 : ℝ) ≤ ENNReal.ofReal (3 * Real.exp 3) * c.V1 q₀ η y := by
      have hp3 : 3 * p ≤ q₀ / 3 := by have : q = q₀ / 18 := rfl; linarith
      have h1 := pw_low (q₀ := q₀) (q := 3 * p) (s := 0) (W := 1) (J := 1) (N := c.N η (1 / η) y) (D := c.D (c.O y)) hy.1 hy.2 ⟨hη0.1.le, hη0.2.le⟩ (c_mem h32)
        ⟨le_rfl, by norm_num⟩ (by linarith) (by linarith) (by linarith)
      rw [mul_one, neg_zero, ENNReal.rpow_zero, one_mul, ← c.Z_eq hη0.1 hy.1 hy.2] at h1
      rw [← ENNReal.rpow_mul, show -p * 3 = -(3 * p) by ring]; exact h1
    refine (add_le_add (add_le_add t1 t2) t3).trans (le_of_eq ?_)
    ring
  have int : ∫⁻ y, A y ^ (-q) ∂P1 ≤ K := by
    refine (lintegral_mono_ae key).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)]
    exact (mul_le_mul_right (h η hη) _).trans le_self_add
  have one : (1 : ℝ≥0∞) ≤ L * ∫⁻ y, A y ∂P1 + 1 / 2 := by
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂P1 := by simp
      _ ≤ ∫⁻ y, (L * A y + L ^ (-q) * A y ^ (-q)) ∂P1 := lintegral_mono fun y => by
          rcases le_total 1 (L * A y) with h1 | h1
          · exact h1.trans le_self_add
          · refine le_trans ?_ le_add_self
            rw [← inv_split hL0 hL hq', ENNReal.rpow_neg]
            exact ENNReal.one_le_inv.2 (ENNReal.rpow_le_one h1 hq'.le)
      _ = L * ∫⁻ y, A y ∂P1 + L ^ (-q) * ∫⁻ y, A y ^ (-q) ∂P1 := by
          rw [lintegral_add_left (mA.const_mul _), lintegral_const_mul _ mA, lintegral_const_mul _ (mA.pow_const _)]
      _ ≤ _ := by gcongr; exact (mul_le_mul_right int _).trans hLq
  have half : (1 / 2 : ℝ≥0∞) ≤ L * ∫⁻ y, A y ∂P1 := by
    have h1 : (1 : ℝ≥0∞) - 1 / 2 ≤ L * ∫⁻ y, A y ∂P1 := tsub_le_iff_right.2 one
    rwa [show (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 by rw [one_div]; exact ENNReal.one_sub_inv_two] at h1
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← one_div]
  calc 1 / 2 * L⁻¹ ≤ L * (∫⁻ y, A y ∂P1) * L⁻¹ := by gcongr
    _ = _ := by rw [mul_right_comm, ENNReal.mul_inv_cancel hL0 hL, one_mul]; rfl

end CriticalFK.P433
