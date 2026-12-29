import CriticalFK.P433Const

/-! P433, part Bo: the statement `Q8_bound`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB
open CriticalFK.S41 (len moveStart state D2 D3 sideLens noise beadLaw beadBy beadShape setLen)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal
namespace CriticalFK.P433

/-- The beads whose right length is in an interval. -/
def Rs (α β : ℝ) : Set HField := {h | (sideLens 2 h).2 ∈ Icc α β}
theorem mRs (α β : ℝ) : MeasurableSet (Rs α β) := mR measurableSet_Icc

theorem R_set (f : ℝ) (h : HField) : (sideLens 2 (setLen 2 .left f h)).2 = Real.exp (2 / 2 * Real.log (f / (len 2 .left h).toReal)) * (sideLens 2 h).2 := by
  show (len 2 .right (shift h _)).toReal = _ * (len 2 .right h).toReal
  rw [len_shift, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Comparison of two lengths on the left. -/
theorem by_scale {f f' α β : ℝ} (hf : 0 < f) (h1 : f ≤ f') (h2 : f' ≤ 2 * f) (h0 : 0 < α) :
    beadBy 2 3 .left f (Rs α β) ≤ ENNReal.ofReal (2 ^ (3 / 2 : ℝ)) * beadBy 2 3 .left f' (Rs α (2 * β)) := by
  have hf' : 0 < f' := hf.trans_le h1
  have m : ∀ a b, Measurable ((Rs a b).indicator (1 : HField → ℝ≥0∞)) := fun a b => measurable_one.indicator (mRs a b)
  have hr : S41.rate 2 3 = 1 / 2 := by unfold S41.rate; rw [drift3]; norm_num
  rw [← lintegral_indicator_one (mRs α β), ← lintegral_indicator_one (mRs α (2 * β)), P435.lintegral_beadBy 3 .left f (m _ _), P435.lintegral_beadBy 3 .left f' (m _ _), hr, ← mul_assoc]
  refine mul_le_mul' ?_ (lintegral_mono fun h => mul_le_mul_right ?_ _)
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    norm_num
    have k1 : (2 * f) ^ (-(3 / 2) : ℝ) ≤ f' ^ (-(3 / 2) : ℝ) := Real.rpow_le_rpow_of_nonpos hf' h2 (by norm_num)
    have k2 : f ^ (-(3 / 2) : ℝ) = 2 ^ (3 / 2 : ℝ) * (2 * f) ^ (-(3 / 2) : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hf.le, ← mul_assoc, ← Real.rpow_add (by norm_num)]; norm_num
    rw [k2]
    exact mul_le_mul_of_nonneg_left k1 (by positivity)
  · by_cases hh : setLen 2 .left f h ∈ Rs α β
    · have hh' : setLen 2 .left f' h ∈ Rs α (2 * β) := by
        have k : (sideLens 2 (setLen 2 .left f h)).2 ∈ Icc α β := hh
        show (sideLens 2 (setLen 2 .left f' h)).2 ∈ Icc α (2 * β)
        rw [R_set] at k ⊢
        have hR : 0 ≤ (sideLens 2 h).2 := ENNReal.toReal_nonneg
        rcases (ENNReal.toReal_nonneg (a := len 2 .left h)).eq_or_lt with e | e
        · rw [← e, div_zero] at k ⊢
          exact ⟨k.1, by linarith [k.1, k.2]⟩
        · have ex : ∀ u : ℝ, 0 < u → Real.exp (2 / 2 * Real.log (u / (len 2 .left h).toReal)) = u / (len 2 .left h).toReal := fun u hu => by
            rw [div_self two_ne_zero, one_mul, Real.exp_log (div_pos hu e)]
          rw [ex f hf] at k
          rw [ex f' hf']
          have a1 : f / (len 2 .left h).toReal ≤ f' / (len 2 .left h).toReal := by gcongr
          have a2 : f' / (len 2 .left h).toReal ≤ 2 * (f / (len 2 .left h).toReal) := by rw [← mul_div_assoc]; gcongr
          exact ⟨k.1.trans (mul_le_mul_of_nonneg_right a1 hR), (mul_le_mul_of_nonneg_right a2 hR).trans (by rw [mul_assoc]; linarith [k.2])⟩
      rw [indicator_of_mem hh, indicator_of_mem hh']; exact le_rfl
    · rw [indicator_of_notMem hh]; exact zero_le

theorem js_low {α β δ : ℝ} (hd : 0 < δ) (h0 : 0 < α) (h1 : 8 * δ ≤ α) (h2 : β + 1 ≤ δ⁻¹) (h : HField) :
    (Rs α β).indicator (fun _ => ENNReal.ofReal (α / 4)) h ≤ JS (ch δ) (fun _ => 1) h := by
  by_cases hh : h ∈ Rs α β
  · rw [indicator_of_mem hh]
    set R := (sideLens 2 h).2 with hR
    have r1 : α ≤ R := hh.1
    have r2 : R ≤ β := hh.2
    calc ENNReal.ofReal (α / 4) ≤ volume (Ioo (R / 4) (R / 2)) := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ∫⁻ t, (Ioo (R / 4) (R / 2)).indicator 1 t := (lintegral_indicator_one measurableSet_Ioo).symm
      _ ≤ JS (ch δ) (fun _ => 1) h := lintegral_mono fun t => by
        by_cases ht : t ∈ Ioo (R / 4) (R / 2)
        · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ Ioo 0 (sideLens 2 h).2 from ⟨by linarith [ht.1], by rw [← hR]; linarith [ht.2]⟩)]
          unfold ch
          simp only [Pi.one_apply, mul_one, ← hR]
          rw [th_one hd (by linarith [ht.1]) (by linarith [ht.2]), th_one hd (by linarith [ht.2]) (by linarith [ht.1])]; norm_num
        · rw [indicator_of_notMem ht]; exact zero_le
  · rw [indicator_of_notMem hh]; exact zero_le

/-- **`Q8_bound`.** -/
theorem Q8_bound_of : CriticalFK.S41.Q8_bound := by
  obtain ⟨κ, C, k0, kt, hC, H⟩ := const
  intro α β h0 hαβ
  set δ : ℝ := min (α / 8) (min 1 (2 * β + 1)⁻¹) with hδ
  have hb : 0 < 2 * β + 1 := by linarith
  have d0 : 0 < δ := lt_min (by linarith) (lt_min one_pos (inv_pos.2 hb))
  have d1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have d2 : 8 * δ ≤ α := by have : δ ≤ α / 8 := min_le_left _ _; linarith
  have d3 : 2 * β + 1 ≤ δ⁻¹ := (le_inv_comm₀ d0 hb).1 ((min_le_right _ _).trans (min_le_right _ _))
  have T := ch_tq d0 d1
  have hT := (H _ _ _ _ T _ ph0_wq).1
  set M := C * (Iw ph0 * KD 1 δ) with hM
  have Mt : M ≠ ⊤ := ENNReal.mul_ne_top hC (ENNReal.mul_ne_top (iw_fin ph0_wq) (KD_lt ENNReal.one_lt_top _).ne)
  set A : ℝ≥0∞ := ENNReal.ofReal (α / 4) with hA
  have A0 : A ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  set E : ℝ≥0∞ := ENNReal.ofReal (2 ^ (3 / 2 : ℝ)) with hE
  have E0 : E ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have key : ∀ f : ℝ, 0 < f → ENNReal.ofReal (f ^ (1 / 2 : ℝ)) * beadBy 2 3 .left f (Rs α β) ≤ E * A⁻¹ * M := fun f hf => by
    have e1 := lhs_TT T.cχ T.cG ph0_wq.w.nn hf
    have low : ENNReal.ofReal (f ^ (1 / 2 : ℝ)) * (A * (E⁻¹ * beadBy 2 3 .left f (Rs α β))) ≤ M := by
      refine le_trans ?_ (e1.le.trans (hT f hf))
      calc ENNReal.ofReal (f ^ (1 / 2 : ℝ)) * (A * (E⁻¹ * beadBy 2 3 .left f (Rs α β)))
          = ∫⁻ _ in Icc f (2 * f), ENNReal.ofReal (f ^ (1 / 2 : ℝ) * f⁻¹) * (A * (E⁻¹ * beadBy 2 3 .left f (Rs α β))) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            field_simp; ring
        _ ≤ ∫⁻ f' in Icc f (2 * f), ENNReal.ofReal (ph0 (f' / f) * f' ^ (1 / 2 : ℝ) * f⁻¹) * ∫⁻ h, JS (ch δ) (fun _ => 1) h ∂beadBy 2 3 .left f' := by
            refine setLIntegral_mono' measurableSet_Icc fun f' hf' => mul_le_mul' ?_ ?_
            · rw [ph0_one ⟨by rw [le_div_iff₀ hf, one_mul]; exact hf'.1, by rw [div_le_iff₀ hf]; exact hf'.2⟩, one_mul]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hf.le hf'.1 (by norm_num)) (inv_pos.2 hf).le)
            · calc A * (E⁻¹ * beadBy 2 3 .left f (Rs α β)) ≤ A * (E⁻¹ * (E * beadBy 2 3 .left f' (Rs α (2 * β)))) := by
                    gcongr; exact by_scale hf hf'.1 hf'.2 h0
                _ = A * beadBy 2 3 .left f' (Rs α (2 * β)) := by rw [← mul_assoc E⁻¹, ENNReal.inv_mul_cancel E0 ENNReal.ofReal_ne_top, one_mul]
                _ = ∫⁻ h, (Rs α (2 * β)).indicator (fun _ => A) h ∂beadBy 2 3 .left f' := (lintegral_indicator_const (mRs _ _) _).symm
                _ ≤ _ := lintegral_mono fun h => js_low d0 h0 d2 d3 h
        _ ≤ _ := lintegral_mono_set fun x hx => (hf.trans_le hx.1 : (0 : ℝ) < x)
    calc ENNReal.ofReal (f ^ (1 / 2 : ℝ)) * beadBy 2 3 .left f (Rs α β) =
          (E * E⁻¹) * (A⁻¹ * A) * (ENNReal.ofReal (f ^ (1 / 2 : ℝ)) * beadBy 2 3 .left f (Rs α β)) := by
          rw [ENNReal.mul_inv_cancel E0 ENNReal.ofReal_ne_top, ENNReal.inv_mul_cancel A0 ENNReal.ofReal_ne_top, one_mul, one_mul]
      _ = E * A⁻¹ * (ENNReal.ofReal (f ^ (1 / 2 : ℝ)) * (A * (E⁻¹ * beadBy 2 3 .left f (Rs α β)))) := by ring
      _ ≤ _ := by gcongr
  have fin : E * A⁻¹ * M ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 A0)) Mt
  refine ⟨(E * A⁻¹ * M).toReal, fun f hf => ?_⟩
  rw [ENNReal.ofReal_toReal fin]
  exact key f hf.1

end CriticalFK.P433
