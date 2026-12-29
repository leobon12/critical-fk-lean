import CriticalFK.P81Threshold
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Pointwise limit and global domination of the rescaled spectral density. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.P81
open S03

/-- The rescaled density of the statement. -/
def q (lam : ℝ) (p : ℕ) (u : ℝ) : ℝ :=
  (p:ℝ)/(cStar*log p)*r (nearCritical lam p) ((u*cStar/p)^2)

lemma cutRoot_le {a b w : ℝ} (ha : 0 < a) (hw : w ∈ Icc a b) :
    F03.cutRoot (a^2) (b^2) (w^2) ≤ w*b := by
  have hw0 := ha.le.trans hw.1
  have hb := hw0.trans hw.2
  apply sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : w^2 ≤ b^2 := by gcongr; exact hw.2
  nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h1), sq_nonneg (w^2)]

lemma q_bounds {lam : ℝ} {p : ℕ} (hp : 2 ≤ p) (hg : Good lam p) {u : ℝ} (hu : 0 ≤ u)
    (h1 : al lam p ≤ u*cStar/p) (h2 : u*cStar/p ≤ be lam p) :
    0 ≤ q lam p u ∧
      q lam p u ≤ be lam p*K (al lam p) (be lam p) 0/log p/(2*π)*u := by
  have hc := P77.cStar_pos
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hlog := log_pos hp1
  have hw : 0 ≤ u*cStar/p := by positivity
  have ha := hg.al_pos
  have hb := ha.trans hg.lt
  have hk := K_nonneg ha hg.lt.le hw
  have hk' := K_antitone ha hg.lt.le hw
  have hr : 0 ≤ F03.cutRoot (al lam p^2) (be lam p^2) ((u*cStar/p)^2) := sqrt_nonneg _
  have hr' := cutRoot_le ha ⟨h1, h2⟩
  unfold q
  rw [hg.dens _ ⟨h1, h2⟩]
  refine ⟨by positivity, ?_⟩
  calc _ ≤ (p:ℝ)/(cStar*log p)*((u*cStar/p*be lam p)/(2*π)*K (al lam p) (be lam p) 0) := by
        gcongr
    _ = _ := by field_simp

lemma scale_zero (u : ℝ) : Tendsto (fun p : ℕ => u*cStar/(p:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma mean_limit (h : CriticalFK.S03.U3_endpoint) {lam : ℝ} (hl : 0 < lam)
    {u : ℝ} (hu : 0 < u) :
    Tendsto (fun p : ℕ => be lam p*K (al lam p) (be lam p) (u*cStar/p)/log p)
      atTop (𝓝 (2/π)) := by
  have hc := P77.cStar_pos
  have hz : 0 ≤ densityThreshold lam := by unfold densityThreshold; positivity
  have hπ := pi_pos
  obtain ⟨hthr, hJ⟩ := threshold_and_mean h hl
  have hpa : Tendsto (fun p : ℕ => (p:ℝ)*al lam p+u*cStar) atTop
      (𝓝 (densityThreshold lam*cStar+u*cStar)) := by
    refine ((hthr.mul_const cStar).add_const (u*cStar)).congr fun p => ?_
    field_simp
  have hq := (be_tendsto h hl).div hpa (by positivity)
  have hlg := (hq.log (by positivity)).mul (tendsto_inv_atTop_zero.comp log_nat_atTop)
  rw [mul_zero] at hlg
  have hlow := (hlg.const_add 1).const_mul (2/π)
  rw [add_zero, mul_one] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hJ
  · filter_upwards [eventually_ge_atTop 2] with p hp
    have hg := good h hl hp
    have hp1 : (1:ℝ) < p := by exact_mod_cast hp
    have hp0 : (0:ℝ) < p := by linarith
    have hlog := log_pos hp1
    have ha := hg.al_pos
    have hb := ha.trans hg.lt
    have hk := K_lower (w := u*cStar/p) ha hg.lt.le (by positivity)
    have e1 : be lam p/(al lam p+u*cStar/p) =
        p*(be lam p/((p:ℝ)*al lam p+u*cStar)) := by field_simp
    rw [e1, log_mul hp0.ne' (by positivity)] at hk
    rw [le_div_iff₀ hlog]
    have hk2 := mul_le_mul_of_nonneg_left hk hb.le
    refine le_trans (le_of_eq ?_) hk2
    simp only [Pi.div_apply, Function.comp_apply]
    generalize log (be lam p/((p:ℝ)*al lam p+u*cStar)) = y
    field_simp
  · filter_upwards [eventually_ge_atTop 2] with p hp
    have hg := good h hl hp
    have hp1 : (1:ℝ) < p := by exact_mod_cast hp
    have hlog := log_pos hp1
    have hb := hg.al_pos.trans hg.lt
    gcongr
    exact K_antitone hg.al_pos hg.lt.le (by positivity)

theorem q_limit (h : CriticalFK.S03.U3_endpoint) {lam : ℝ} (hl : 0 < lam)
    {u : ℝ} (hu : densityThreshold lam < u) :
    Tendsto (fun p : ℕ => q lam p u) atTop
      (𝓝 (sqrt (u^2-densityThreshold lam^2)/π^2)) := by
  have hc := P77.cStar_pos
  have hz : 0 ≤ densityThreshold lam := by unfold densityThreshold; positivity
  have hu0 : 0 < u := hz.trans_lt hu
  have hπ := pi_pos
  obtain ⟨hthr, _⟩ := threshold_and_mean h hl
  have hb := be_tendsto h hl
  have hroot := ((tendsto_const_nhds (x := u^2)).sub (hthr.pow 2)).mul
    ((hb.pow 2).sub ((scale_zero u).pow 2)) |>.sqrt
  have hβ : 0 < π*cStar/2 := by positivity
  have hsq : 0 ≤ u^2-densityThreshold lam^2 := by nlinarith
  have hroot' := ((hroot.div hb hβ.ne').mul (mean_limit h hl hu0)).div_const (2*π)
  have he : sqrt ((u^2-densityThreshold lam^2)*((π*cStar/2)^2-0^2))/(π*cStar/2)*(2/π)/(2*π) =
      sqrt (u^2-densityThreshold lam^2)/π^2 := by
    rw [zero_pow two_ne_zero, sub_zero, sqrt_mul hsq, sqrt_sq hβ.le]
    field_simp
  rw [he] at hroot'
  apply hroot'.congr'
  filter_upwards [eventually_ge_atTop 2, hthr.eventually (gt_mem_nhds hu),
    (scale_zero u).eventually (gt_mem_nhds (half_pos hβ)),
    hb.eventually (lt_mem_nhds (half_lt_self hβ))] with p hp h1 h2 h3
  have hg := good h hl hp
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hlog := log_pos hp1
  have hbp := hg.al_pos.trans hg.lt
  have h4 : al lam p ≤ u*cStar/p := by
    rw [div_lt_iff₀ hc] at h1
    rw [le_div_iff₀ hp0]
    linarith
  unfold q
  rw [hg.dens _ ⟨h4, (h2.trans h3).le⟩]
  have h5 : sqrt ((u^2-((p:ℝ)*al lam p/cStar)^2)*(be lam p^2-(u*cStar/p)^2)) =
      p/cStar*F03.cutRoot (al lam p^2) (be lam p^2) ((u*cStar/p)^2) := by
    unfold F03.cutRoot
    rw [← sqrt_sq (show 0 ≤ (p:ℝ)/cStar by positivity), ← sqrt_mul (by positivity)]
    congr 1
    field_simp
  simp only [Pi.div_apply]
  rw [h5]
  field_simp

lemma exp_error (lam : ℝ) :
    Tendsto (fun p : ℕ => (p:ℝ)*(exp (lam*v p)-1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun p : ℕ => (p:ℝ)*v p) atTop (𝓝 0) := by
    have h2 := (isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    apply h2.congr'
    filter_upwards [eventually_ge_atTop 2] with p hp
    have hp0 : (0:ℝ) < p := by positivity
    simp only [Function.comp_apply, id, v]
    field_simp
  have h2 := (exp_quotient lam).mul h1
  rw [mul_zero] at h2
  apply h2.congr'
  filter_upwards [eventually_ge_atTop 2] with p hp
  have hv := (P70.units_positive p hp).2
  field_simp

lemma c_ratio (lam : ℝ) (p : ℕ) : c (nearCritical lam p)/cStar = exp (lam*v p) := by
  rw [c_near, mul_div_cancel_left₀ _ P77.cStar_pos.ne']

lemma power_eq {lam u : ℝ} {p : ℕ} (hp : 0 < p) :
    c (nearCritical lam p)/cStar-u/p = 1+((p:ℝ)*(exp (lam*v p)-1)-u)/p := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  rw [c_ratio]
  field_simp
  ring

lemma power_le {lam u : ℝ} {p : ℕ} (hp : 0 < p)
    (h1 : (p:ℝ)*(exp (lam*v p)-1) ≤ 1) (h0 : 0 ≤ c (nearCritical lam p)/cStar-u/p) :
    (c (nearCritical lam p)/cStar-u/p)^p ≤ 3*exp (-u) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have h2 : c (nearCritical lam p)/cStar-u/p ≤ exp ((1-u)/p) := by
    rw [power_eq hp]
    refine le_trans ?_ (add_one_le_exp _)
    rw [add_comm]
    gcongr
  calc _ ≤ (exp ((1-u)/p))^p := pow_le_pow_left₀ h0 h2 p
    _ = exp 1*exp (-u) := by
      rw [← exp_nat_mul, ← exp_add]
      congr 1
      field_simp
      ring
    _ ≤ _ := by gcongr; linarith [exp_one_lt_d9]

lemma power_limit (lam u : ℝ) :
    Tendsto (fun p : ℕ => (c (nearCritical lam p)/cStar-u/p)^p) atTop (𝓝 (exp (-u))) := by
  have h1 : Tendsto (fun p : ℕ => (p:ℝ)*(((p:ℝ)*(exp (lam*v p)-1)-u)/p)) atTop (𝓝 (-u)) := by
    have h2 := (exp_error lam).sub_const u
    rw [zero_sub] at h2
    apply h2.congr'
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp
    field_simp
  apply (tendsto_one_add_pow_exp_of_tendsto h1).congr'
  filter_upwards [eventually_ge_atTop 1] with p hp
  rw [power_eq hp]

end CriticalFK.P81
