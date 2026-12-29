import CriticalFK.F14SpineCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace CriticalFK.F14
open Filter Set
open scoped Topology

theorem spinePowerPrimitive_atTop :
    Tendsto spinePowerPrimitive atTop (𝓝 0) := by
  have hi : Tendsto (fun v : ℝ => 1 + v⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_inv_atTop_zero.const_add (1 : ℝ)
  have hl := ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hi).const_mul (-2)
  simp only [Real.log_one, mul_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  have he : 1 + v⁻¹ = (1 + v) / v := by field_simp; ring
  change -2 * Real.log (1 + v⁻¹) = spinePowerPrimitive v
  rw [he, Real.log_div (by linarith) (ne_of_gt hv)]
  unfold spinePowerPrimitive
  ring

theorem spinePowerPrimitive_gap (ε : ℝ) :
    spinePowerPrimitive (-ε) - spinePowerPrimitive ε =
      2 * (Real.log (1 + ε) - Real.log (1 - ε)) := by
  simp only [spinePowerPrimitive, Real.log_neg_eq_log, ← sub_eq_add_neg]
  ring

theorem spinePowerPrimitive_gap_zero :
    Tendsto (fun ε => spinePowerPrimitive (-ε) - spinePowerPrimitive ε) (𝓝 0) (𝓝 0) := by
  simp_rw [spinePowerPrimitive_gap]
  have hplus : ContinuousAt (fun ε : ℝ => Real.log (1 + ε)) 0 := by fun_prop (disch := norm_num)
  have hminus : ContinuousAt (fun ε : ℝ => Real.log (1 - ε)) 0 := by fun_prop (disch := norm_num)
  simpa using (hplus.tendsto.sub hminus.tendsto).const_mul 2

theorem spineLogPrimitive_gap {ε : ℝ} (he : ε ≠ 0)
    (hm : 1 - ε ≠ 0) (hp : 1 + ε ≠ 0) :
    spineLogPrimitive (-ε) - spineLogPrimitive ε =
      (Real.log (1 - ε) + Real.log (1 + ε)) / ε -
        2 * (Real.log ε * ε) / (1 - ε ^ 2) +
        2 * (Real.log (1 + ε) - Real.log (1 - ε)) := by
  have hs : 1 - ε ^ 2 ≠ 0 := by
    have h : 1 - ε ^ 2 = (1 - ε) * (1 + ε) := by ring
    rw [h]
    exact mul_ne_zero hm hp
  simp only [spineLogPrimitive, Real.log_neg_eq_log, ← sub_eq_add_neg]
  field_simp
  ring

theorem log_symmetric_quotient_zero :
    Tendsto (fun ε : ℝ => (Real.log (1 - ε) + Real.log (1 + ε)) / ε)
      (𝓝[>] 0) (𝓝 0) := by
  have hm : HasDerivAt (fun ε : ℝ => Real.log (1 - ε)) (-1) 0 := by
    convert! (Real.hasDerivAt_log (by norm_num : (1 - (0 : ℝ)) ≠ 0)).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_sub 1) using 1 <;> norm_num
  have hp : HasDerivAt (fun ε : ℝ => Real.log (1 + ε)) 1 0 := by
    convert! (Real.hasDerivAt_log (by norm_num : (1 + (0 : ℝ)) ≠ 0)).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_add 1) using 1 <;> norm_num
  have hh := (hm.add hp).tendsto_slope_zero_right
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hh

theorem spineLogPrimitive_gap_zero :
    Tendsto (fun ε => spineLogPrimitive (-ε) - spineLogPrimitive ε)
      (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun ε : ℝ => 1 - ε ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hid.pow 2)
  have hlog : Tendsto (fun ε : ℝ => Real.log ε * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero (r := (1 : ℝ)) (by norm_num)
  have hfirst := log_symmetric_quotient_zero.sub
    ((hlog.const_mul 2).div hden (by norm_num))
  have hlast : Tendsto (fun ε : ℝ => 2 * (Real.log (1 + ε) - Real.log (1 - ε)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [spinePowerPrimitive_gap] using
      spinePowerPrimitive_gap_zero.mono_left nhdsWithin_le_nhds
  have hh := hfirst.add hlast
  simp only [mul_zero, zero_div, sub_zero, add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with ε he hlt
  change 0 < ε at he
  exact (spineLogPrimitive_gap (ne_of_gt he) (by linarith) (by linarith)).symm

theorem spineLogPrimitive_atTop :
    Tendsto spineLogPrimitive atTop (𝓝 0) := by
  have ht : Tendsto (fun v : ℝ => 1 + v) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.2 ⟨b, fun v hv => by linarith⟩
  have hA : Tendsto (fun v : ℝ => Real.log (1 + v) / v) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 (by norm_num)).comp ht
    simpa [Function.comp_def] using h
  have hB : Tendsto (fun v : ℝ => Real.log v / (1 + v)) atTop (𝓝 0) := by
    simpa [add_comm] using Real.tendsto_pow_log_div_mul_add_atTop 1 1 1 (by norm_num)
  have hh := (hA.neg.sub hB).add spinePowerPrimitive_atTop
  change Tendsto (fun v => -Real.log (1 + v) / v - Real.log v / (1 + v) +
    2 * (Real.log v - Real.log (1 + v))) atTop (𝓝 0)
  simpa [spinePowerPrimitive, neg_div] using hh

noncomputable def pvTruncation (f : ℝ → ℝ) (ε R : ℝ) : ℝ :=
  (∫ v in (-1 / 2 : ℝ)..(-ε), f v) + ∫ v in ε..R, f v

theorem pvTruncation_primitive (f P : ℝ → ℝ)
    (hP : ∀ a b : ℝ, (∀ v ∈ uIcc a b, v ≠ 0 ∧ 1 + v ≠ 0) →
      (∫ v in a..b, f v) = P b - P a)
    (hl : P (-1 / 2) = 0) {ε R : ℝ} (he : 0 < ε) (hs : ε < 1 / 2)
    (hR : ε ≤ R) : pvTruncation f ε R = P R + (P (-ε) - P ε) := by
  have hneg : ∀ v ∈ uIcc (-1 / 2 : ℝ) (-ε), v ≠ 0 ∧ 1 + v ≠ 0 := by
    rw [uIcc_of_le (by linarith)]
    intro v hv
    exact ⟨by rcases hv with ⟨_, hu⟩; linarith,
      by rcases hv with ⟨hl, _⟩; linarith⟩
  have hpos : ∀ v ∈ uIcc ε R, v ≠ 0 ∧ 1 + v ≠ 0 := by
    rw [uIcc_of_le hR]
    intro v hv
    rcases hv with ⟨hl, _⟩
    exact ⟨by linarith, by linarith⟩
  rw [pvTruncation, hP _ _ hneg, hP _ _ hpos, hl]
  ring

theorem pvTruncation_tendsto (f P : ℝ → ℝ)
    (hP : ∀ a b : ℝ, (∀ v ∈ uIcc a b, v ≠ 0 ∧ 1 + v ≠ 0) →
      (∫ v in a..b, f v) = P b - P a)
    (hl : P (-1 / 2) = 0) (htop : Tendsto P atTop (𝓝 0))
    (hgap : Tendsto (fun ε => P (-ε) - P ε) (𝓝[>] 0) (𝓝 0))
    (ε R : ℕ → ℝ) (he : Tendsto ε atTop (𝓝[>] 0)) (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => pvTruncation f (ε n) (R n)) atTop (𝓝 0) := by
  have he0 : Tendsto ε atTop (𝓝 0) := he.mono_right nhdsWithin_le_nhds
  have hεpos : ∀ᶠ n in atTop, 0 < ε n := he.eventually eventually_mem_nhdsWithin
  have hεsmall : ∀ᶠ n in atTop, ε n < 1 / 2 :=
    he0.eventually (eventually_lt_nhds (by norm_num))
  have hRlarge : ∀ᶠ n in atTop, 1 ≤ R n := hR.eventually (eventually_ge_atTop 1)
  have hh := (htop.comp hR).add (hgap.comp he)
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [hεpos, hεsmall, hRlarge] with n hpos hsmall hlarge
  exact (pvTruncation_primitive f P hP hl hpos hsmall (by linarith)).symm

theorem spinePower_principal_value (ε R : ℕ → ℝ)
    (he : Tendsto ε atTop (𝓝[>] 0)) (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => pvTruncation spinePowerIntegrand (ε n) (R n)) atTop (𝓝 0) := by
  exact pvTruncation_tendsto _ _ (fun _ _ h => spinePower_integral h)
    spinePowerPrimitive_left spinePowerPrimitive_atTop
    (spinePowerPrimitive_gap_zero.mono_left nhdsWithin_le_nhds) ε R he hR

theorem spineLog_principal_value (ε R : ℕ → ℝ)
    (he : Tendsto ε atTop (𝓝[>] 0)) (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => pvTruncation spineLogIntegrand (ε n) (R n)) atTop (𝓝 0) := by
  exact pvTruncation_tendsto _ _ (fun _ _ h => spineLog_integral h)
    spineLogPrimitive_left spineLogPrimitive_atTop spineLogPrimitive_gap_zero ε R he hR

end CriticalFK.F14
