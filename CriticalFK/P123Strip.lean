import CriticalFK.P123Lat
import CriticalFK.P123Window
import CriticalFK.P90Strip
import CriticalFK.S04Statements4

/-!
# P123: inverse moments of the strip perimeter, below and at the critical value
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P123

open CriticalFK.S04

theorem drift_mem {γ : ℝ} (hγ : Subcritical γ) : drift γ ∈ Icc (0 : ℝ) 2 := by
  have h1 : 1 < γ := lt_of_le_of_lt (Real.one_le_sqrt.2 (by norm_num)) hγ.1
  have e : drift γ = 2 / γ - γ / 2 := by
    unfold drift Q QuantumZipper.Qc; ring
  refine ⟨(P90.drift_pos (sub_mem' hγ)).le, ?_⟩
  rw [e]
  have : 2 / γ ≤ 2 := div_le_self zero_le_two h1.le
  linarith

/-- The radial deficit on the window is at most its oscillation. -/
theorem deficit_le_osc {a : ℝ} {w : TwoSided} (hw : S06O2.GoodTwo w) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    radialDeficit a w t ≤ CriticalFK.S06.radialOscillation a 2 w 0 := by
  have h0 : radialDeficit a w ((0 : ℤ) : ℝ) = 0 := by
    rw [deficit_eq, Int.cast_zero, side, ite_eq_left le_rfl, map_zero]
    exact S03S2.condPos_zero (fun i => (hw.2.2 i).1) _ _
  have hc : Continuous fun t : ℝ => |radialDeficit a w t - radialDeficit a w ((0 : ℤ) : ℝ)| :=
    ((S06O2.hat_good a hw).1.neg.sub continuous_const).abs
  have hb : BddAbove ((fun t => |radialDeficit a w t - radialDeficit a w ((0 : ℤ) : ℝ)|) ''
      Icc (((0 : ℤ) : ℝ) - 2) (((0 : ℤ) : ℝ) + 2)) := (isCompact_Icc.image hc).bddAbove
  have h1 := le_csSup hb ⟨t, ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩, rfl⟩
  refine le_trans ?_ h1
  show _ ≤ |radialDeficit a w t - radialDeficit a w ((0 : ℤ) : ℝ)|
  rw [h0, sub_zero]
  exact le_abs_self _

/-- **The perimeter is at least the lateral length in the interval, times the radial factor.** -/
theorem perimeter_ge {γ : ℝ} (hγ : Subcritical γ) : ∀ᵐ ω ∂stripNoiseLaw,
    latLen γ ω.2 ≤ ENNReal.ofReal (Real.exp (CriticalFK.S06.radialOscillation (drift γ) 2 ω.1 0)) *
      shapePerimeter γ ω := by
  have hγ' := sub_mem' hγ
  have hlp : IsProbabilityMeasure (gaussField hWin latH) := (S03F3.gauss_self S03F3.exists_latH).1
  have hg : ∀ᵐ ω ∂stripNoiseLaw, S06O2.GoodTwo ω.1 ∧ S04C1.Base γ ω.2 := by
    have a1 := (Measure.quasiMeasurePreserving_fst (μ := twoSided) (ν := gaussField hWin latH)).ae
      S06O2.ae_goodTwo
    have a2 := (Measure.quasiMeasurePreserving_snd (μ := twoSided) (ν := gaussField hWin latH)).ae
      (S04C1.base_ae hγ')
    exact a1.and a2
  filter_upwards [hg, P90.strip_bead hγ'] with ω ⟨hb, hY⟩ hs
  obtain ⟨b, Y⟩ := ω
  set c := wedgeDrift γ 2 with hc
  have hcd : c = drift γ := P90.wedge_drift hγ'
  have e1 : shapePerimeter γ (b, Y) = (ENNReal.ofReal (gap γ))⁻¹ *
      (bankTotal γ (P90.bead γ (b, Y)) .left + bankTotal γ (P90.bead γ (b, Y)) .right) := by
    rw [shapePerimeter, stripLengthInitial, ite_eq_right hγ.2.ne, ← hs, P90.boundary_total]
  have e2 := S04C1.bank_bead c 0 hb hY .right
  have e2' : bankTotal γ (P90.bead γ (b, Y)) .right =
      ∫⁻ x, S04C1.wt c (γ / 2) b x ∂(qLen γ (latField γ Y)).restrict Side.right.ray := by
    rw [P90.bead, e2]; simp
  have hJ : J3 ⊆ Side.right.ray := by
    intro x hx
    simp only [Side.ray, mem_ofPred_eq, Side.sign]
    linarith [hx.1]
  set O := CriticalFK.S06.radialOscillation (drift γ) 2 b 0 with hO
  have e3 : ENNReal.ofReal (Real.exp (-O)) * edgeLen γ {0}ᶜ (latField γ Y) J3 ≤
      bankTotal γ (P90.bead γ (b, Y)) .right := by
    rw [e2', ← setLIntegral_const, S04C1.qLen_eq]
    refine (setLIntegral_mono' measurableSet_Ioo fun x hx => ?_).trans
      (lintegral_mono' (Measure.restrict_mono hJ le_rfl) le_rfl)
    have hl := log_window (S03A9A.real_ball.2 (J3_sub hx))
    rw [Complex.norm_real] at hl
    have h1 := deficit_le_osc (a := drift γ) hb hl
    have h0 : 0 ≤ radialDeficit (drift γ) b (Real.log ‖x‖) := by
      rw [deficit_eq]; exact condPos_nonneg _ _ _ _
    unfold S04C1.wt
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have e : hat 2 c b (Real.log ‖x‖) = -radialDeficit (drift γ) b (Real.log ‖x‖) := by
      rw [hcd, radialDeficit, neg_neg]
    rw [e]
    have := hγ'.1
    have := hγ'.2
    nlinarith
  have e4 : edgeLen γ {0}ᶜ (latField γ Y) J3 ≤
      ENNReal.ofReal (Real.exp O) * bankTotal γ (P90.bead γ (b, Y)) .right := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_right e3 _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul]
  rw [e1, latLen_eq, mul_left_comm]
  exact mul_le_mul_right (e4.trans (mul_le_mul_right le_add_self _)) _

/-- **Inverse moments of the perimeter below the critical value.** -/
theorem perimeter_neg (h1 : CriticalFK.S04.L4_1_inverse) {q : ℝ} (hq : 0 < q) :
    ∃ γ₀ : ℝ, Subcritical γ₀ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2,
      ∫⁻ ω, shapePerimeter γ ω ^ (-q) ∂stripNoiseLaw ≤ C := by
  obtain ⟨γ₀, hγ₀, C, hC, hb⟩ := lat_neg h1 (q := q * 2) (by positivity)
  obtain ⟨M, hM, hosc⟩ := osc_moment 2 (q := q * 2) (R := 2) (by positivity) two_pos
  refine ⟨γ₀, hγ₀, M + C, ENNReal.add_lt_top.2 ⟨hM.lt_top, hC⟩, fun γ hγ => ?_⟩
  have hγ' : Subcritical γ := ⟨hγ₀.1.trans hγ.1, hγ.2⟩
  have hlp : IsProbabilityMeasure (gaussField hWin latH) := (S03F3.gauss_self S03F3.exists_latH).1
  let F : TwoSided → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (Real.exp (q * 2 * CriticalFK.S06.radialOscillation (drift γ) 2 w 0))
  let G : HField → ℝ≥0∞ := fun Y => latLen γ Y ^ (-(q * 2))
  have hF : AEMeasurable F twoSided := ENNReal.measurable_ofReal.comp_aemeasurable
    (Real.measurable_exp.comp_aemeasurable ((aemeasurable_osc _ two_pos 0).const_mul _))
  have hG : AEMeasurable G (gaussField hWin latH) := (aem_latLen γ).pow_const _
  have hpt : ∀ᵐ ω ∂stripNoiseLaw, shapePerimeter γ ω ^ (-q) ≤ F ω.1 + G ω.2 := by
    filter_upwards [perimeter_ge hγ'] with ω h
    refine (low_pow hq (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top h).trans ?_
    refine (mul_le_sq _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm _ (q * 2)]
    · rw [← ENNReal.rpow_mul, neg_mul]
  have m1 : (stripNoiseLaw).map Prod.fst = twoSided := by
    show (twoSided.prod (gaussField hWin latH)).map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have m2 : (stripNoiseLaw).map Prod.snd = gaussField hWin latH := by
    show (twoSided.prod (gaussField hWin latH)).map Prod.snd = _
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hF' : AEMeasurable F (stripNoiseLaw.map Prod.fst) := by rwa [m1]
  have hG' : AEMeasurable G (stripNoiseLaw.map Prod.snd) := by rwa [m2]
  refine (lintegral_mono_ae hpt).trans ?_
  have hF2 : AEMeasurable (fun ω : StripNoise => F ω.1) stripNoiseLaw := hF'.comp_measurable measurable_fst
  rw [lintegral_add_left' hF2]
  refine add_le_add ?_ ?_
  · have e := lintegral_map' hF' measurable_fst.aemeasurable
    rw [m1] at e
    exact e.symm.le.trans (hosc _ (drift_mem hγ') 0)
  · have e := lintegral_map' hG' measurable_snd.aemeasurable
    rw [m2] at e
    exact e.symm.le.trans (hb γ hγ)

end CriticalFK.P123
