import CriticalFK.P433Err
import CriticalFK.P433Det2
import CriticalFK.P433Dom2

/-! P433, part L: from small errors to the hypotheses of the deterministic statement. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB MoT.S24N9A
open MoT.S04L4 (dil)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P433

theorem ep_small {η a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hd : dDr η ∈ Icc (0 : ℝ) 1) {z : ℂ} {r : ℝ} (hz : ‖z‖ < r) (hr : r ≤ 1) : |ep a η z| ≤ 4 * r := by
  refine (ep_le ha hd z).trans ?_
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  have h1 : Real.exp (-1) < 0.368 := by
    have hE : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [show ((0.368 : ℝ)⁻¹) < 2.7182818283 by norm_num]
  have e1 : ‖(Real.exp (-1) : ℂ) * z‖ ≤ 0.368 * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right h1.le h0
  have u1 : ‖1 + (Real.exp (-1) : ℂ) * z‖ ≤ 1 + 0.368 * ‖z‖ := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have u2 : 1 - 0.368 * ‖z‖ ≤ ‖1 + (Real.exp (-1) : ℂ) * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-((Real.exp (-1) : ℂ) * z))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this; linarith
  have hp : 0 < 1 - 0.368 * ‖z‖ := by linarith
  have hp' := hp.trans_le u2
  have l1 : Real.log ‖1 + (Real.exp (-1) : ℂ) * z‖ ≤ 0.368 * ‖z‖ := (Real.log_le_sub_one_of_pos hp').trans (by linarith)
  have l2 : -(2 * ‖z‖) ≤ Real.log ‖1 + (Real.exp (-1) : ℂ) * z‖ := by
    have h3 := Real.one_sub_inv_le_log_of_pos hp'
    have h4 : ‖1 + (Real.exp (-1) : ℂ) * z‖⁻¹ ≤ (1 - 0.368 * ‖z‖)⁻¹ := inv_anti₀ hp u2
    have h5 : (1 - 0.368 * ‖z‖)⁻¹ ≤ 1 + 2 * ‖z‖ := by
      rw [inv_le_comm₀ hp (by linarith), ← one_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have : |Real.log ‖1 + (Real.exp (-1) : ℂ) * z‖| ≤ 2 * ‖z‖ := abs_le.2 ⟨l2, by linarith⟩
  linarith

variable {g : ℝ} {c : Cpl} {S : Sq g} {x M' : ℝ} {n : ℕ} {r : TwoSided × Om}

/-- The error of the field near the tag. -/
def sn (c : Cpl) (S : Sq g) (x M' : ℝ) (n : ℕ) (r : TwoSided × Om) : ℝ := (er1 c S x M' n r).toReal + 4 * Real.exp (-(La c S x M' n r / 2))

theorem scale_in {L : ℝ} {z : ℂ} (h : ‖z‖ < Real.exp (L / 2)) : ‖(Real.exp (-L) : ℂ) * z‖ < Real.exp (-(L / 2)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-L) * ‖z‖ < Real.exp (-L) * Real.exp (L / 2) := mul_lt_mul_of_pos_left h (Real.exp_pos _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- **The field at the tag is close to the bead of the main term.** -/
theorem Fx.close (h32 : S.η n ∈ Ioo (3 / 2 : ℝ) 2) (F : Fx c (S.H n) (1 / S.η n) (S.l n) x M' r) (h1 : er1 c S x M' n r ≠ ⊤) :
    ∃ w, Cl (S.η n) (La c S x M' n r) (Real.exp (La c S x M' n r / 2)) (sn c S x M' n r) (c.k (S.H n) (1 / S.η n) (S.l n) x M' r)
      (c.kB (S.H n) (1 / S.η n) (S.l n) x M' r) w := by
  obtain ⟨gg, g1, g2, g3, g4⟩ := F.z2
  have hL : 0 < La c S x M' n r := F.L0
  have ha := a_mem h32
  refine ⟨_, F.tg, Real.exp_pos _, Real.exp_le_exp.2 (by linarith), cont_err ((cont_ep (1 / S.η n) (S.η n)).add g1) _, g4, ?_, fun z h0 hz => ?_⟩
  · unfold sn; positivity
  · have h2 := scale_in hz
    have h3 : Real.exp (-(La c S x M' n r / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have i0 : 0 ≤ ((Real.exp (-La c S x M' n r) : ℂ) * z).im := by
      rw [Complex.im_ofReal_mul]; exact mul_nonneg (Real.exp_pos _).le h0
    have b1 := sz_bound (p := (c.Y r.2, c.Y' r.2)) g1 g3 h3 i0 h2
    have b2 : |gg ((Real.exp (-La c S x M' n r) : ℂ) * z)| ≤ (er1 c S x M' n r).toReal := by
      rw [← ENNReal.toReal_ofReal (abs_nonneg _)]; exact ENNReal.toReal_mono h1 b1
    have b3 := ep_small (η := S.η n) (a := 1 / S.η n) ⟨by linarith [ha.1], ha.2⟩ (dDr_mem h32) h2 h3
    exact (abs_add_le _ _).trans (by unfold sn; linarith)

theorem out_set (L : ℝ) : {t : ℝ | Real.exp L ≤ ‖(t - Real.exp 1) / Real.exp (-L)‖} = outR := by
  ext t
  show Real.exp L ≤ _ ↔ 1 ≤ |t - Real.exp 1|
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos (-L)), Real.exp_neg, div_inv_eq_mul]
  exact le_mul_iff_one_le_left (Real.exp_pos _)

theorem out_setC (L : ℝ) : {t : ℂ | Real.exp L ≤ ‖(t - (Real.exp 1 : ℝ)) / (Real.exp (-L) : ℝ)‖} = outC := by
  ext t
  show Real.exp L ≤ _ ↔ 1 ≤ ‖t - (Real.exp 1 : ℝ)‖
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, div_inv_eq_mul]
  exact le_mul_iff_one_le_left (Real.exp_pos _)

/-- **The masses far from the tag.** -/
theorem Fx.tails (h32 : S.η n ∈ Ioo (3 / 2 : ℝ) 2) (hx : 0 < x) (F : Fx c (S.H n) (1 / S.η n) (S.l n) x M' r) {K : ℝ} (hK : |c.xi (S.η n) (1 / S.η n) r.2| ≤ K) :
    zL (S.η n) (La c S x M' n r) (c.k (S.H n) (1 / S.η n) (S.l n) x M' r) {y | Real.exp (La c S x M' n r / 2) ≤ ‖y‖} ≤
      ENNReal.ofReal (Real.exp (1 + (|M'| + K))) * er3 c S x M' n r + er5 c S x n r ∧
    zA (S.η n) (La c S x M' n r) (c.k (S.H n) (1 / S.η n) (S.l n) x M' r) {y | Real.exp (La c S x M' n r / 2) ≤ ‖y‖} ≤
      ENNReal.ofReal (Real.exp (2 + 2 * (|M'| + K))) * er4 c S x M' n r + er6 c S x n r := by
  have hη0 : S.η n ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [h32.1], h32.2⟩
  have ha := a_mem h32
  have ha' : 1 / S.η n ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have hlx : 0 < S.l n * x := mul_pos (S.l0 n) hx
  have gd := bd_good hη0 (m := M' + c.xi (S.η n) (1 / S.η n) r.2) (F.cts (dDr (S.η n))) F.lY
  have hm : |M' + c.xi (S.η n) (1 / S.η n) r.2| ≤ |M'| + K := (abs_add_le _ _).trans (by linarith)
  have hm0 := abs_nonneg (M' + c.xi (S.η n) (1 / S.η n) r.2)
  have hm1 := le_abs_self (M' + c.xi (S.η n) (1 / S.η n) r.2)
  have cw := cont_err (cont_ep (1 / S.η n) (S.η n)) (La c S x M' n r)
  have ue := u_eq hη0.1 F.X0.1 F.X0.2 hlx
  constructor
  · set L := La c S x M' n r
    have mB : MeasurableSet ({y : ℝ | Real.exp (L / 2) ≤ ‖y‖} ∩ {y | ‖y‖ < Real.exp L}) :=
      (measurableSet_le measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)
    have h1 := (zl_sand hη0 F.tg.edge gd.1 cw F.z1 (B := {y : ℝ | Real.exp (L / 2) ≤ ‖y‖} ∩ {y | ‖y‖ < Real.exp L})
      (fun y hy => ⟨fun h => absurd hy.1 (by rw [h]; simp [Real.exp_pos]), hy.2⟩) mB (s := 1)
      (fun y hy => Fx.err h32 ha' (by rw [Complex.norm_real]; exact hy.2))).1
    have h2 : {y : ℝ | Real.exp (L / 2) ≤ ‖y‖} ⊆ ({y : ℝ | Real.exp (L / 2) ≤ ‖y‖} ∩ {y | ‖y‖ < Real.exp L}) ∪ {y | Real.exp L ≤ ‖y‖} := fun y hy => by
      by_cases h : ‖y‖ < Real.exp L
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr (not_lt.1 h)
    refine (measure_mono h2).trans ((measure_union_le _ _).trans (add_le_add (h1.trans ?_) (le_of_eq ?_)))
    · rw [bd_ln hη0 (F.cts _) F.lY, Measure.smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (measure_mono inter_subset_left)
      nlinarith [hη0.1, hη0.2]
    · rw [zL, Measure.map_apply (meas_zl _) (measurableSet_le measurable_const measurable_norm)]
      rw [show (fun t : ℝ => (t - Real.exp 1) / Real.exp (-L)) ⁻¹' {y | Real.exp L ≤ ‖y‖} = outR from out_set L, F.farL _ subset_rfl meas_outR, ue, mul_assoc]
      rfl
  · set L := La c S x M' n r
    have mU : MeasurableSet {z : ℂ | z.im ≤ 0} := measurableSet_le Complex.measurable_im measurable_const
    have mB : MeasurableSet ({y : ℂ | Real.exp (L / 2) ≤ ‖y‖} ∩ {y | ‖y‖ < Real.exp L}) :=
      (measurableSet_le measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)
    have h1 := (za_sand hη0 F.tg.area gd.2 (cw.mono subset_union_left) F.z1 (B := ({y : ℂ | Real.exp (L / 2) ≤ ‖y‖} ∩ {y | ‖y‖ < Real.exp L}) \ {z | z.im ≤ 0})
      (fun y hy => S11ZA.mem_ballWin.2 ⟨hy.1.2, (not_le.1 hy.2 : 0 < y.im)⟩) (mB.diff mU) (s := 1)
      (fun y hy => Fx.err h32 ha' hy.1.2)).1
    rw [measure_sdiff_null (za_off hη0), measure_sdiff_null (ar_off hη0)] at h1
    have h2 : {y : ℂ | Real.exp (L / 2) ≤ ‖y‖} ⊆ ({y : ℂ | Real.exp (L / 2) ≤ ‖y‖} ∩ {y | ‖y‖ < Real.exp L}) ∪ {y | Real.exp L ≤ ‖y‖} := fun y hy => by
      by_cases h : ‖y‖ < Real.exp L
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr (not_lt.1 h)
    refine (measure_mono h2).trans ((measure_union_le _ _).trans (add_le_add (h1.trans ?_) (le_of_eq ?_)))
    · rw [bd_ar hη0 (F.cts _) F.lY, Measure.smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (measure_mono inter_subset_left)
      nlinarith [hη0.1, hη0.2]
    · rw [zA, Measure.map_apply (meas_za _) (measurableSet_le measurable_const measurable_norm)]
      rw [show (fun t : ℂ => (t - (Real.exp 1 : ℝ)) / (Real.exp (-L) : ℝ)) ⁻¹' {y | Real.exp L ≤ ‖y‖} = outC from out_setC L, F.farA _ subset_rfl meas_outC]
      have e : ∀ v : ℝ, ENNReal.ofReal (Real.exp (S.η n * v)) = ENNReal.ofReal (Real.exp (S.η n / 2 * v)) ^ (2 : ℝ) := fun v => by
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; ring
      rw [e, ue, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.ofReal_rpow_of_pos hlx, mul_assoc]
      rfl

end CriticalFK.P433
