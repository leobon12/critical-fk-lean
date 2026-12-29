import CriticalFK.P81Arcsine
import CriticalFK.P81LogInversion
import CriticalFK.P77
import CriticalFK.P70Units

/-! The spectral cut at the near-critical fugacity: `p α / c* → π √(λ/2)`. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.P81
open S03

def al (lam : ℝ) (p : ℕ) : ℝ := alpha (nearCritical lam p) (spectralCut (nearCritical lam p))
def be (lam : ℝ) (p : ℕ) : ℝ := beta (nearCritical lam p) (spectralCut (nearCritical lam p))

lemma c_near (lam : ℝ) (p : ℕ) : c (nearCritical lam p) = cStar*exp (lam*v p) := by
  rw [← P77.c_X]
  unfold c nearCritical
  rw [neg_mul, exp_neg]
  have := P77.X_pos
  field_simp

lemma near_pos (lam : ℝ) (p : ℕ) : 0 < nearCritical lam p :=
  mul_pos P77.X_pos (exp_pos _)

lemma near_lt {lam : ℝ} (hl : 0 < lam) {p : ℕ} (hp : 2 ≤ p) : nearCritical lam p < X := by
  have hv := (P70.units_positive p hp).2
  have : exp (-lam*v p) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  unfold nearCritical
  nlinarith [P77.X_pos]

lemma near_tendsto {lam : ℝ} (hl : 0 < lam) :
    Tendsto (nearCritical lam) atTop (𝓝[<] X) := by
  apply tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun p => X*exp (-lam*v p)) atTop (𝓝 (X*exp (-lam*0))) :=
      ((continuous_exp.tendsto _).comp (P70.v_tendsto.const_mul (-lam))).const_mul X
    rw [mul_zero, exp_zero, mul_one] at h
    exact h
  · filter_upwards [eventually_ge_atTop 2] with p hp
    exact near_lt hl hp

/-- Everything needed about one cut below criticality. -/
structure Good (lam : ℝ) (p : ℕ) : Prop where
  res : IsResolvent (nearCritical lam p) (spectralCut (nearCritical lam p))
  al_pos : 0 < al lam p
  lt : al lam p < be lam p
  c_le : c (nearCritical lam p) ≤ be lam p
  dens : ∀ w ∈ Icc (al lam p) (be lam p), r (nearCritical lam p) (w^2) =
    F03.cutRoot (al lam p^2) (be lam p^2) (w^2)/(2*π)*K (al lam p) (be lam p) w
  norm : (al lam p*(be lam p*K (al lam p) (be lam p) 0))^2 = 8*(exp (2*(lam*v p))-1)

theorem good (h : CriticalFK.S03.U3_endpoint) {lam : ℝ} (hl : 0 < lam) {p : ℕ}
    (hp : 2 ≤ p) : Good lam p := by
  have hx := near_pos lam p
  have hxX := near_lt hl hp
  have hC := P77.resolvent_of_endpoint h _ hx hxX
  obtain ⟨hD, hm, _, _⟩ := P76.isResolvent_hilbert hC
  obtain ⟨_, heq⟩ := P77.E3_4_of _ _ _ _ hD
  have hn := P77.normalization hD hm
  have hap : 0 < al lam p := sub_pos.mpr hC.2.2.2.2.1
  have hlt : al lam p < be lam p := by
    have := hC.1.trans_lt hC.2.1
    unfold al be alpha beta; linarith
  refine ⟨hC, hap, hlt, ?_, ?_, ?_⟩
  · have := hC.1
    unfold be beta; linarith
  · intro w hw
    have hw0 : 0 ≤ w := hap.le.trans hw.1
    have h1 := heq (w^2) ⟨by change al lam p^2 ≤ w^2; gcongr; exact hw.1,
      by change w^2 ≤ be lam p^2; gcongr; exact hw.2⟩
    rw [F03.inversionDensity, sqrt_sq hw0] at h1
    exact h1
  · change c (nearCritical lam p)^2-al lam p^2*be lam p^2*
      F03.moment (al lam p^2) (be lam p^2) (-1)^2 = 8 at hn
    rw [c_near, mul_pow, P77.cStar_sq, ← K_zero] at hn
    have he : exp (2*(lam*v p)) = exp (lam*v p)^2 := by
      rw [← exp_nat_mul]; norm_num
    rw [he]
    linear_combination -hn

lemma al_tendsto_zero (h : CriticalFK.S03.U3_endpoint) {lam : ℝ} (hl : 0 < lam) :
    Tendsto (al lam) atTop (𝓝 0) := h.2.2.1.comp (near_tendsto hl)

lemma be_tendsto (h : CriticalFK.S03.U3_endpoint) {lam : ℝ} (hl : 0 < lam) :
    Tendsto (be lam) atTop (𝓝 (π*cStar/2)) := h.2.2.2.1.comp (near_tendsto hl)

lemma exp_quotient (lam : ℝ) :
    Tendsto (fun p : ℕ => (exp (lam*v p)-1)/v p) atTop (𝓝 lam) := by
  have hd : HasDerivAt (fun x : ℝ => exp (lam*x)) lam 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul lam).exp
  have hs := hd.tendsto_slope_zero
  have hv : Tendsto v atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨P70.v_tendsto, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with p hp
    exact (P70.units_positive p hp).2.ne'
  refine (hs.comp hv).congr fun p => ?_
  simp only [Function.comp_apply, zero_add, mul_zero, exp_zero, smul_eq_mul]
  ring

/-- `√(8(e^{2λv}-1)) p/log p → 4√λ`, in the form used for `α β m₋₁`. -/
lemma product_tendsto (h : CriticalFK.S03.U3_endpoint) {lam : ℝ} (hl : 0 < lam) :
    Tendsto (fun p : ℕ => al lam p*(be lam p*K (al lam p) (be lam p) 0)*(p/log p))
      atTop (𝓝 (4*sqrt lam)) := by
  have h1 := ((exp_quotient (2*lam)).const_mul 8).sqrt
  have he : sqrt (8*(2*lam)) = 4*sqrt lam := by
    rw [show 8*(2*lam) = 4^2*lam by ring, sqrt_mul (by positivity), sqrt_sq (by norm_num)]
  rw [he] at h1
  apply h1.congr'
  filter_upwards [eventually_ge_atTop 2] with p hp
  have hg := good h hl hp
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp
  have hlog := log_pos hp1
  have hk := K_nonneg hg.al_pos hg.lt.le le_rfl
  have hb := hg.al_pos.trans hg.lt
  have ha := hg.al_pos
  rw [← sqrt_sq (show 0 ≤ al lam p*(be lam p*K (al lam p) (be lam p) 0)*(p/log p) by positivity)]
  congr 1
  rw [mul_pow, hg.norm]
  unfold v
  field_simp

theorem threshold_and_mean (h : CriticalFK.S03.U3_endpoint) {lam : ℝ} (hl : 0 < lam) :
    Tendsto (fun p : ℕ => (p:ℝ)*al lam p/cStar) atTop (𝓝 (densityThreshold lam)) ∧
    Tendsto (fun p : ℕ => be lam p*K (al lam p) (be lam p) 0/log p) atTop (𝓝 (2/π)) := by
  have hc := P77.cStar_pos
  have hgood : ∀ᶠ p in atTop, Good lam p := by
    filter_upwards [eventually_ge_atTop 2] with p hp using good h hl hp
  obtain ⟨h1, h2⟩ := log_inversion (a := al lam) (b := be lam)
    (J := fun p => be lam p*K (al lam p) (be lam p) 0) (β := π*cStar/2) (κ := 4*sqrt lam)
    (by positivity) (by positivity) (hgood.mono fun p hg => hg.al_pos)
    (al_tendsto_zero h hl) (be_tendsto h hl)
    (hgood.mono fun p hg => by
      have hb := hg.al_pos.trans hg.lt
      have := mul_le_mul_of_nonneg_left (K_lower (w := 0) hg.al_pos hg.lt.le le_rfl) hb.le
      rw [add_zero] at this
      refine le_trans (le_of_eq ?_) this
      field_simp)
    (hgood.mono fun p hg => by
      have hb := hg.al_pos.trans hg.lt
      refine (mul_le_mul_of_nonneg_left (K_upper hg.al_pos hg.lt.le) hb.le).trans (le_of_eq ?_)
      field_simp)
    (product_tendsto h hl)
  refine ⟨?_, h2⟩
  have h3 := h1.div_const cStar
  convert h3 using 2
  unfold densityThreshold
  rw [eq_div_iff hc.ne']
  have he : sqrt (lam/2)*cStar = 2*sqrt lam := by
    unfold cStar F03.cStar
    rw [← sqrt_mul (by positivity), show lam/2*8 = 2^2*lam by ring,
      sqrt_mul (by positivity), sqrt_sq (by norm_num)]
  linear_combination π*he

end CriticalFK.P81
