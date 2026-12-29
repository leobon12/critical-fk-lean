import CriticalFK.P433Zl
import CriticalFK.P433Neg

/-! P433, part D: the length on the right of the tag, against the height, with uniform small moments (positive and negative). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB MoT.S24N9A
open MoT.S04L4 (dil)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P433

variable {η a l x M' : ℝ}

/-- The sample of the bead. -/
def Cpl.om (c : Cpl) (H : Hlf (dDr η)) (l x M' : ℝ) (Z : Om → HField) (r : TwoSided × Om) : TwoSided × HField :=
  (r.1, dil hWin (-c.L H l x M' r.1) (Z r.2))

theorem Cpl.mpom (c : Cpl) (H : Hlf (dDr η)) (l x M' : ℝ) {Z : Om → HField} (mZ : Measurable Z) (hZ : P1.map Z = latL) :
    MeasurePreserving (c.om H l x M' Z) QQ (twoSided.prod latL) := by
  refine MeasurePreserving.skew_product (f := id) (g := fun b q => dil hWin (-c.L H l x M' b) (Z q)) (MeasurePreserving.id _) ?_
    (ae_of_all _ fun b => ?_)
  · exact c.mdil H x M' mZ
  · exact ((dil_pres (-c.L H l x M' b)).comp ⟨mZ, hZ⟩).map_eq

/-- Heights and lengths of a bead. -/
theorem bd_ln (hη : η ∈ Ioo (0 : ℝ) 2) {d m : ℝ} {b : TwoSided} (hb : Continuous (hat 2 d b)) {Y : HField} (H : LG η Y) :
    ln η (bd d η m b Y) = ENNReal.ofReal (Real.exp (η / 2 * m)) • ln η (hl d η (b, Y)) :=
  ln_shift hη (rd_edge hη hb H).1 m

theorem bd_ar (hη : η ∈ Ioo (0 : ℝ) 2) {d m : ℝ} {b : TwoSided} (hb : Continuous (hat 2 d b)) {Y : HField} (H : LG η Y) :
    ar η (bd d η m b Y) = ENNReal.ofReal (Real.exp (η * m)) • ar η (hl d η (b, Y)) :=
  ar_shift hη (rd_area hη hb H).1 m

/-- The factor of the height. -/
def Cpl.Z (c : Cpl) (η a : ℝ) (q : Om) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (η / 2 * c.xi η a q))
/-- The far length. -/
def Cpl.N (c : Cpl) (η a : ℝ) (q : Om) : ℝ≥0∞ := ln η (tagFld η a 1 (c.Gs q) 0) outR

theorem e_split (η m ξ : ℝ) : ENNReal.ofReal (Real.exp (η / 2 * (m + ξ))) = ENNReal.ofReal (Real.exp (η / 2 * m)) * ENNReal.ofReal (Real.exp (η / 2 * ξ)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring

theorem u_eq (hη : 0 < η) {X : ℝ≥0∞} (h0 : X ≠ 0) (ht : X ≠ ⊤) (hlx : 0 < l * x) :
    ENNReal.ofReal (Real.exp (η / 2 * (2 / η * Real.log (l * x / X.toReal)))) = ENNReal.ofReal (l * x) * X⁻¹ := by
  have hX := ENNReal.toReal_pos h0 ht
  rw [show η / 2 * (2 / η * Real.log (l * x / X.toReal)) = Real.log (l * x / X.toReal) by field_simp, Real.exp_log (by positivity),
    div_eq_mul_inv, ENNReal.ofReal_mul hlx.le, ENNReal.ofReal_inv_of_pos hX, ENNReal.ofReal_toReal ht]

theorem Fx.err (hη : η ∈ Ioo (3 / 2 : ℝ) 2) (ha : a ∈ Icc (0 : ℝ) 1) {L : ℝ} {z : ℂ} (hz : ‖z‖ < Real.exp L) :
    |ep a η ((Real.exp (-L) : ℂ) * z)| ≤ 1 := by
  refine (ep_le ha (dDr_mem hη) _).trans ?_
  have h1 : ‖(Real.exp (-L) : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos L), mul_one]; exact hz
  linarith [log_bd h1]

theorem Jp_small {x : ℝ} (hx : x ∈ Jp) : 0 < x ∧ x < 1 :=
  ⟨(Real.exp_pos _).trans hx.1, hx.2.trans (Real.exp_lt_one_iff.2 (by norm_num))⟩

/-- **The length on the right.** -/
theorem Fx.right (hη : η ∈ Ioo (3 / 2 : ℝ) 2) (ha : a ∈ Icc (0 : ℝ) 1) {c : Cpl} {H : Hlf (dDr η)} (hlx : 0 < l * x) (hu : 2 / η * Real.log (l * x) < M')
    {r : TwoSided × Om} (F : Fx c H a l x M' r) :
    ln η (c.k H a l x M' r) (Ioi (Real.exp 1)) ≤ ENNReal.ofReal (Real.exp (η / 2 * M')) *
      (ENNReal.ofReal (Real.exp 1) * (c.Z η a r.2 * ln η (hl (dDr η) η (c.om H l x M' c.Y r)) univ) + (c.X η a r.2)⁻¹ * c.N η a r.2) ∧
    ENNReal.ofReal (Real.exp (η / 2 * M')) * (c.Z η a r.2 * ln η (hl (dDr η) η (c.om H l x M' c.Y r)) Jp) ≤
      ENNReal.ofReal (Real.exp 1) * ln η (c.k H a l x M' r) (Ioi (Real.exp 1)) := by
  have hη0 : η ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hη.1], hη.2⟩
  set L := c.L H l x M' r.1
  have hL1 : 1 < Real.exp L := Real.one_lt_exp_iff.2 F.L0
  have hcL := Real.exp_pos (-L)
  have g := bd_good hη0 (m := M' + c.xi η a r.2) (F.cts (dDr η)) F.lY
  have cw := cont_err (cont_ep a η) L
  have hs : ∀ {B : Set ℝ}, B ⊆ JL L → ∀ x ∈ B, |(fun z => ep a η ((Real.exp (-L) : ℂ) * z)) (x : ℂ)| ≤ 1 := fun hB x hx =>
    Fx.err hη ha (by rw [Complex.norm_real]; exact (hB hx).2)
  have eκ : ∀ B, ln η (bd (dDr η) η (M' + c.xi η a r.2) r.1 (dil hWin (-L) (c.Y r.2))) B =
      ENNReal.ofReal (Real.exp (η / 2 * M')) * (c.Z η a r.2 * ln η (hl (dDr η) η (c.om H l x M' c.Y r)) B) := fun B => by
    rw [bd_ln hη0 (F.cts _) F.lY, Measure.smul_apply, smul_eq_mul, e_split, mul_assoc]; rfl
  constructor
  · have hsub : Ioi (Real.exp 1) ⊆ P433.tg L '' Ioo 0 (Real.exp L) ∪ outR := fun t ht => by
      have ht : Real.exp 1 < t := ht
      by_cases h : t < Real.exp 1 + 1
      · refine Or.inl ⟨Real.exp L * (t - Real.exp 1), ⟨mul_pos (Real.exp_pos _) (by linarith), by nlinarith [Real.exp_pos L]⟩, ?_⟩
        unfold P433.tg; rw [← mul_assoc, ← Real.exp_add]; simp
      · refine Or.inr (show 1 ≤ |t - Real.exp 1| from ?_)
        rw [abs_of_pos (by linarith)]; linarith [not_lt.1 h]
    have hB : Ioo 0 (Real.exp L) ⊆ JL L := fun x hx => ⟨hx.1.ne', by rw [abs_of_pos hx.1]; exact hx.2⟩
    have h1 := (zl_sand hη0 F.tg.edge g.1 cw F.z1 hB measurableSet_Ioo (hs hB)).1
    rw [zL_apply η L _ measurableSet_Ioo, eκ] at h1
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [mul_add]
    refine add_le_add (h1.trans ?_) ?_
    · rw [mul_left_comm]; gcongr; exact subset_univ _
    · rw [F.farL _ subset_rfl meas_outR, u_eq hη0.1 F.X0.1 F.X0.2 hlx, mul_assoc]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      rw [← Real.exp_log hlx]
      refine Real.exp_le_exp.2 ?_
      have h2 := mul_lt_mul_of_pos_left hu (half_pos hη0.1)
      rw [show η / 2 * (2 / η * Real.log (l * x)) = Real.log (l * x) by have := hη0.1.ne'; field_simp] at h2
      exact h2.le
  · have hB : Jp ⊆ JL L := fun x hx => ⟨(Jp_small hx).1.ne', by rw [abs_of_pos (Jp_small hx).1]; exact (Jp_small hx).2.trans hL1⟩
    have h1 := (zl_sand hη0 F.tg.edge g.1 cw F.z1 hB measurableSet_Ioo (hs hB)).2
    have e9 : zL η L (c.k H a l x M' r) Jp = _ := zL_apply η L _ measurableSet_Ioo
    rw [eκ, e9] at h1
    refine h1.trans (mul_le_mul_right (measure_mono ?_) _)
    rintro _ ⟨x, hx, rfl⟩
    show Real.exp 1 < Real.exp (-L) * x + Real.exp 1
    linarith [mul_pos hcL (Jp_small hx).1]

/-- The same for the bead of the main term. -/
theorem kB_right (hη : η ∈ Ioo (0 : ℝ) 2) {c : Cpl} {H : Hlf (dDr η)} {r : TwoSided × Om} (hb : Continuous (hat 2 (dDr η) r.1))
    (h : LG η (dil hWin (-c.L H l x M' r.1) (c.Y' r.2))) (B : Set ℝ) :
    ln η (c.kB H a l x M' r) B = ENNReal.ofReal (Real.exp (η / 2 * M')) * (c.Z η a r.2 * ln η (hl (dDr η) η (c.om H l x M' c.Y' r)) B) := by
  unfold Cpl.kB
  rw [bd_ln hη hb h, Measure.smul_apply, smul_eq_mul, e_split, mul_assoc]; rfl

end CriticalFK.P433
