import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-! Inversion of `a log(1/a) ~ κ log p / p` along a sequence. -/
noncomputable section
open Real Filter
open scoped Topology

namespace CriticalFK.P81

lemma log_nat_atTop : Tendsto (fun p : ℕ => log (p:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma log_div_self : Tendsto (fun x : ℝ => log x/x) atTop (𝓝 0) :=
  isLittleO_log_id_atTop.tendsto_div_nhds_zero

/-- If `J` is the logarithm of `b/a` up to `O(1)` and `a J p/log p` converges,
then `p a` converges and `log(b/a)` is equivalent to `log p`. -/
theorem log_inversion {a b J : ℕ → ℝ} {β κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ)
    (ha : ∀ᶠ p in atTop, 0 < a p) (ha0 : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 β))
    (hlo : ∀ᶠ p in atTop, 2/π*log (b p/a p) ≤ J p)
    (hup : ∀ᶠ p in atTop, J p ≤ 2/π*(log (b p/a p)+4))
    (h : Tendsto (fun p : ℕ => a p*J p*(p/log p)) atTop (𝓝 κ)) :
    Tendsto (fun p : ℕ => p*a p) atTop (𝓝 (κ*π/2)) ∧
      Tendsto (fun p : ℕ => J p/log p) atTop (𝓝 (2/π)) := by
  have hπ := pi_pos
  have hbpos : ∀ᶠ p in atTop, 0 < b p := hb.eventually (lt_mem_nhds hβ)
  have hainv : Tendsto (fun p => (a p)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨ha0, ha⟩)
  have hratio : Tendsto (fun p => b p/a p) atTop atTop := by
    simpa only [div_eq_mul_inv] using hb.pos_mul_atTop hβ hainv
  have hl : Tendsto (fun p => log (b p/a p)) atTop atTop := tendsto_log_atTop.comp hratio
  have hlinv : Tendsto (fun p => (log (b p/a p))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hl
  have hlpos := hl.eventually_gt_atTop 0
  have hp1 := log_nat_atTop.eventually_gt_atTop 0
  have hp0 : ∀ᶠ p : ℕ in atTop, (0:ℝ) < p :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop 0
  have hJ : Tendsto (fun p => J p/log (b p/a p)) atTop (𝓝 (2/π)) := by
    have hu : Tendsto (fun p => 2/π*(1+4*(log (b p/a p))⁻¹)) atTop (𝓝 (2/π)) := by
      simpa using ((hlinv.const_mul 4).const_add 1).const_mul (2/π)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [hlo, hlpos] with p h1 h2
      exact (le_div_iff₀ h2).mpr h1
    · filter_upwards [hup, hlpos] with p h1 h2
      rw [div_le_iff₀ h2]
      have e := inv_mul_cancel₀ h2.ne'
      calc J p ≤ _ := h1
        _ = 2/π*(1+4*(log (b p/a p))⁻¹)*log (b p/a p) := by linear_combination (-(8/π))*e
  have hal : Tendsto (fun p : ℕ => a p*log (b p/a p)*(p/log p)) atTop (𝓝 (κ*π/2)) := by
    have h1 := h.div hJ (by positivity)
    have he : κ/(2/π) = κ*π/2 := by field_simp
    rw [he] at h1
    apply h1.congr'
    filter_upwards [hlpos, hlo, hp1] with p h2 h3 h4
    have hJp : 0 < J p := lt_of_lt_of_le (by positivity) h3
    simp only [Pi.div_apply]
    field_simp
  have hκ' : 0 < κ*π/2 := by positivity
  have hloglim := hal.log hκ'.ne'
  have hself : Tendsto (fun p => log (log (b p/a p))/log (b p/a p)) atTop (𝓝 0) :=
    log_div_self.comp hl
  have hpself : Tendsto (fun p : ℕ => log (log (p:ℝ))/log p) atTop (𝓝 0) :=
    log_div_self.comp log_nat_atTop
  have hnum : Tendsto (fun p : ℕ => (log p-log (log (p:ℝ)))/log (b p/a p)) atTop (𝓝 1) := by
    have h1 := ((hloglim.sub (hb.log hβ.ne')).mul hlinv).add
      (tendsto_const_nhds (x := (1:ℝ))) |>.sub hself
    simp only [mul_zero, zero_add, sub_zero] at h1
    apply h1.congr'
    filter_upwards [hlpos, hp1, hp0, ha, hbpos] with p h2 h3 h4 h5 h6
    have e1 : log (a p*log (b p/a p)*(p/log p)) =
        log (a p)+log (log (b p/a p))+(log p-log (log (p:ℝ))) := by
      rw [log_mul (by positivity) (by positivity), log_mul h5.ne' h2.ne',
        log_div h4.ne' h3.ne']
    have e2 : log (a p) = log (b p)-log (b p/a p) := by
      rw [log_div h6.ne' h5.ne']; ring
    rw [e1, e2]
    generalize log (log (b p/a p)) = y
    field_simp
    ring
  have hden : Tendsto (fun p : ℕ => (log p-log (log (p:ℝ)))/log p) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1:ℝ))).sub hpself
    simp only [sub_zero] at h1
    apply h1.congr'
    filter_upwards [hp1] with p h2
    field_simp
  have hquot : Tendsto (fun p : ℕ => log (b p/a p)/log p) atTop (𝓝 1) := by
    have h1 := hden.div hnum one_ne_zero
    rw [div_one] at h1
    apply h1.congr'
    filter_upwards [hlpos, hp1, hnum.eventually (lt_mem_nhds one_pos)] with p h2 h3 h4
    have h5 : log (p:ℝ)-log (log (p:ℝ)) ≠ 0 := by
      intro h; rw [h, zero_div] at h4; exact lt_irrefl _ h4
    simp only [Pi.div_apply]
    field_simp
  constructor
  · have h1 := hal.div hquot one_ne_zero
    rw [div_one] at h1
    apply h1.congr'
    filter_upwards [hlpos, hp1] with p h2 h3
    simp only [Pi.div_apply]
    field_simp
  · have h1 := hJ.mul hquot
    rw [mul_one] at h1
    apply h1.congr'
    filter_upwards [hlpos, hp1] with p h2 h3
    field_simp

end CriticalFK.P81
