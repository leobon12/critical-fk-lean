import CriticalFK.P81Density
import CriticalFK.S03StatementsVolume

/-! Triangular-array dominated convergence for the moment integral, and U3.densityLimit. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.P81
open S03

def cut (lam : ℝ) (p : ℕ) : Cut := spectralCut (nearCritical lam p)
def cc (lam : ℝ) (p : ℕ) : ℝ := c (nearCritical lam p)

/-- The contribution of the negative part of the cut. -/
def negPart (lam : ℝ) (p : ℕ) : ℝ := ∫ y in (cut lam p).left..0, (y/cStar)^p*(cut lam p).rho y

/-- The rescaled integrand on the nonnegative part, extended by zero. -/
def J (lam : ℝ) (p : ℕ) : ℝ → ℝ :=
  (Ioc ((p:ℝ)*al lam p/cStar) ((p:ℝ)*cc lam p/cStar)).indicator
    (fun u => (cc lam p/cStar-u/p)^p*q lam p u)

lemma rho_nonneg {lam : ℝ} {p : ℕ} (hg : Good lam p) {y : ℝ}
    (hy : y ∈ Icc (cut lam p).left (cut lam p).right) : 0 ≤ (cut lam p).rho y := by
  obtain ⟨_, _, _, _, _, _, _, h1, h2, h3, _⟩ := hg.res
  rcases eq_or_lt_of_le hy.1 with h | h
  · rw [← h]; exact h1.ge
  rcases eq_or_lt_of_le hy.2 with h' | h'
  · rw [h']; exact h2.ge
  · exact (h3 y ⟨h, h'⟩).le

lemma rho_int {lam : ℝ} {p : ℕ} (hg : Good lam p) {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (ha : (cut lam p).left ≤ a) (hab : a ≤ b) (hb : b ≤ (cut lam p).right) :
    IntervalIntegrable (fun y => f y*(cut lam p).rho y) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hf.continuousOn.mul (hg.res.2.2.2.2.2.1.mono (Icc_subset_Icc ha hb))

lemma negPart_bound {lam eps : ℝ} {p : ℕ} (hg : Good lam p) (he : eps ≤ 1)
    (hgap : |(cut lam p).left| ≤ (1-eps)*cStar) : |negPart lam p| ≤ (1-eps)^p := by
  have hc := P77.cStar_pos
  have hl : (cut lam p).left ≤ 0 := hg.res.1
  have hr : 0 < (cut lam p).right := hg.res.2.1
  have hm : (∫ y in (cut lam p).left..(cut lam p).right, (cut lam p).rho y) = 1 :=
    hg.res.2.2.2.2.2.2.2.2.2.2.1
  have hi1 : IntervalIntegrable (cut lam p).rho volume (cut lam p).left 0 := by
    simpa using rho_int hg (continuous_const (y := (1:ℝ))) le_rfl hl hr.le
  have hi2 : IntervalIntegrable (cut lam p).rho volume 0 (cut lam p).right := by
    simpa using rho_int hg (continuous_const (y := (1:ℝ))) hl hr.le le_rfl
  have h1 : (∫ y in (cut lam p).left..0, (cut lam p).rho y) ≤ 1 := by
    rw [← hm, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have : 0 ≤ ∫ y in (0:ℝ)..(cut lam p).right, (cut lam p).rho y :=
      intervalIntegral.integral_nonneg hr.le
        fun y hy => rho_nonneg hg ⟨hl.trans hy.1, hy.2⟩
    linarith
  calc |negPart lam p| ≤ ∫ y in (cut lam p).left..0, (1-eps)^p*(cut lam p).rho y := by
        rw [← Real.norm_eq_abs]
        apply intervalIntegral.norm_integral_le_of_norm_le hl _ (hi1.const_mul _)
        refine Eventually.of_forall fun y hy => ?_
        have hy' : y ∈ Icc (cut lam p).left (cut lam p).right := ⟨hy.1.le, hy.2.trans hr.le⟩
        rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (rho_nonneg hg hy')]
        apply mul_le_mul_of_nonneg_right _ (rho_nonneg hg hy')
        apply pow_le_pow_left₀ (abs_nonneg _)
        rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
        refine le_trans ?_ hgap
        rw [abs_of_nonpos hy.2, abs_of_nonpos hl]
        linarith [hy.1]
    _ = (1-eps)^p*∫ y in (cut lam p).left..0, (cut lam p).rho y :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (1-eps)^p := mul_le_of_le_one_right (pow_nonneg (by linarith) p) h1

lemma al_eq (lam : ℝ) (p : ℕ) : al lam p = cc lam p-(cut lam p).right := rfl

lemma q_eq {lam : ℝ} {p : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    q lam p u = (p:ℝ)/(cStar*log p)*(cut lam p).rho (cc lam p-cStar/p*u) := by
  have hc := P77.cStar_pos
  unfold q r cutDensity
  rw [sqrt_sq (by positivity)]
  have e : u*cStar/p = cStar/p*u := by ring
  rw [e]
  rfl

theorem moment_split {lam : ℝ} {p : ℕ} (hp : 2 ≤ p) (hg : Good lam p) :
    F p (nearCritical lam p)/cStar^p =
      negPart lam p+8*log p/(p:ℝ)^2*∫ u, J lam p u := by
  have hc := P77.cStar_pos
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hlog := log_pos hp1
  have hl : (cut lam p).left ≤ 0 := hg.res.1
  have hr : 0 < (cut lam p).right := hg.res.2.1
  have hm : F p (nearCritical lam p) =
      ∫ y in (cut lam p).left..(cut lam p).right, y^p*(cut lam p).rho y :=
    hg.res.2.2.2.2.2.2.2.2.2.2.2.1 p
  have hcont : Continuous (fun y : ℝ => (y/cStar)^p) := by fun_prop
  have h1 : F p (nearCritical lam p)/cStar^p =
      negPart lam p+∫ y in (0:ℝ)..(cut lam p).right, (y/cStar)^p*(cut lam p).rho y := by
    unfold negPart
    rw [intervalIntegral.integral_add_adjacent_intervals
      (rho_int hg hcont le_rfl hl hr.le) (rho_int hg hcont hl hr.le le_rfl), hm,
      ← intervalIntegral.integral_div]
    congr 1
    ext y
    rw [div_pow]
    ring
  have hsub := intervalIntegral.smul_integral_comp_sub_mul
    (a := (p:ℝ)*al lam p/cStar) (b := (p:ℝ)*cc lam p/cStar)
    (fun y => (y/cStar)^p*(cut lam p).rho y) (cStar/p) (cc lam p)
  have e1 : cc lam p-cStar/p*((p:ℝ)*cc lam p/cStar) = 0 := by field_simp; ring
  have e2 : cc lam p-cStar/p*((p:ℝ)*al lam p/cStar) = (cut lam p).right := by
    rw [al_eq]; field_simp; ring
  rw [e1, e2] at hsub
  have hle : (p:ℝ)*al lam p/cStar ≤ (p:ℝ)*cc lam p/cStar := by
    gcongr
    rw [al_eq]; linarith
  rw [h1, ← hsub, J, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hle, smul_eq_mul]
  congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hle] at hu
  have hu0 : 0 ≤ u := le_trans (by have := hg.al_pos; positivity) hu.1
  dsimp only
  rw [q_eq hu0]
  have e3 : (cc lam p-cStar/p*u)/cStar = cc lam p/cStar-u/p := by field_simp
  rw [e3, ← P77.cStar_sq]
  field_simp

lemma J_measurable {lam : ℝ} {p : ℕ} (hp : 2 ≤ p) (hg : Good lam p) :
    AEStronglyMeasurable (J lam p) volume := by
  have hc := P77.cStar_pos
  have hp0 : (0:ℝ) < p := by positivity
  have ha := hg.al_pos
  unfold J
  rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc]
  have h1 : ContinuousOn (fun u => (cc lam p/cStar-u/p)^p*
      ((p:ℝ)/(cStar*log p)*(cut lam p).rho (cc lam p-cStar/p*u)))
      (Ioc ((p:ℝ)*al lam p/cStar) ((p:ℝ)*cc lam p/cStar)) := by
    apply ContinuousOn.mul (by fun_prop)
    apply continuousOn_const.mul
    apply hg.res.2.2.2.2.2.1.comp (by fun_prop)
    intro u hu
    have h3 := (div_lt_iff₀ hc).mp hu.1
    have h4 := (le_div_iff₀ hc).mp hu.2
    have h5 : cStar/p*u*p = u*cStar := by field_simp
    have h6 : (cut lam p).left ≤ 0 := hg.res.1
    rw [al_eq] at h3
    constructor
    · refine h6.trans (sub_nonneg.mpr ?_)
      by_contra hn
      push Not at hn
      nlinarith
    · change cc lam p-cStar/p*u ≤ (cut lam p).right
      by_contra hn
      push Not at hn
      nlinarith
  apply (h1.aestronglyMeasurable measurableSet_Ioc).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [q_eq (le_trans (by positivity) hu.1.le)]

/-- The global bounds, with explicit constant three. -/
theorem global_bounds (h : CriticalFK.S03.U3_endpoint) {lam : ℝ} (hl : 0 < lam) :
    ∀ᶠ p : ℕ in atTop, 2 ≤ p ∧ Good lam p ∧ ∀ u : ℝ, 0 ≤ u →
      al lam p ≤ u*cStar/p → u*cStar/p ≤ cc lam p →
        0 ≤ q lam p u ∧ q lam p u ≤ 3*u ∧ 0 ≤ cc lam p/cStar-u/p ∧
          (cc lam p/cStar-u/p)^p ≤ 3*exp (-u) := by
  have hc := P77.cStar_pos
  have hπ := pi_gt_three
  have hJ := (threshold_and_mean h hl).2
  have h1 : (2:ℝ)/π < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  filter_upwards [eventually_ge_atTop 2, hJ.eventually (gt_mem_nhds h1),
    (exp_error lam).eventually (gt_mem_nhds one_pos)] with p hp h2 h3
  have hg := good h hl hp
  refine ⟨hp, hg, fun u hu h4 h5 => ?_⟩
  have hp0 : (0:ℝ) < p := by positivity
  obtain ⟨h6, h7⟩ := q_bounds hp hg hu h4 (h5.trans hg.c_le)
  have h8 : 0 ≤ cc lam p/cStar-u/p := by
    rw [sub_nonneg, le_div_iff₀ hc]
    refine le_trans (le_of_eq ?_) h5
    ring
  refine ⟨h6, h7.trans ?_, h8, power_le (by omega) h3.le h8⟩
  apply mul_le_mul_of_nonneg_right _ hu
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem J_integral_limit (h : CriticalFK.S03.U3_endpoint) {lam : ℝ} (hl : 0 < lam) :
    Tendsto (fun p : ℕ => ∫ u, J lam p u) atTop
      (𝓝 (∫ u in Ioi (densityThreshold lam),
        exp (-u)*(sqrt (u^2-densityThreshold lam^2)/π^2))) := by
  have hc := P77.cStar_pos
  have hz : 0 ≤ densityThreshold lam := by unfold densityThreshold; positivity
  have hgl := global_bounds h hl
  have hthr := (threshold_and_mean h hl).1
  rw [← integral_indicator measurableSet_Ioi]
  apply tendsto_integral_filter_of_dominated_convergence
    ((Ioi (0:ℝ)).indicator fun u => 9*(u*exp (-u)))
  · filter_upwards [hgl] with p hp using J_measurable hp.1 hp.2.1
  · filter_upwards [hgl] with p hp
    refine Eventually.of_forall fun u => ?_
    have hp0 : (0:ℝ) < p := by have := hp.1; positivity
    have ha := hp.2.1.al_pos
    unfold J
    by_cases hu : u ∈ Ioc ((p:ℝ)*al lam p/cStar) ((p:ℝ)*cc lam p/cStar)
    · have hu0 : 0 < u := lt_trans (by positivity) hu.1
      obtain ⟨h1, h2, h3, h4⟩ := hp.2.2 u hu0.le
        (by rw [le_div_iff₀ hp0]; linarith [(div_lt_iff₀ hc).mp hu.1])
        (by rw [div_le_iff₀ hp0]; linarith [(le_div_iff₀ hc).mp hu.2])
      rw [indicator_of_mem hu, indicator_of_mem (mem_Ioi.mpr hu0),
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg h3 p) h1)]
      calc _ ≤ 3*exp (-u)*(3*u) := by gcongr
        _ = _ := by ring
    · rw [indicator_of_notMem hu, norm_zero]
      apply indicator_nonneg
      intro v hv
      have : 0 < v := hv
      positivity
  · rw [integrable_indicator_iff measurableSet_Ioi]
    apply Integrable.const_mul
    have h1 := Real.GammaIntegral_convergent (s := 2) (by norm_num)
    refine h1.congr_fun (fun u hu => ?_) measurableSet_Ioi
    norm_num [mul_comm]
  · have hne : ∀ᵐ u : ℝ, u ≠ densityThreshold lam := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hne] with u hu
    rcases lt_or_gt_of_ne hu with hu | hu
    · rw [indicator_of_notMem (by simpa using hu.le)]
      apply tendsto_const_nhds.congr'
      filter_upwards [hthr.eventually (lt_mem_nhds hu)] with p hp
      rw [J, indicator_of_notMem]
      exact fun h1 => absurd h1.1 (not_lt.mpr hp.le)
    · rw [indicator_of_mem (mem_Ioi.mpr hu)]
      apply ((power_limit lam u).mul (q_limit h hl hu)).congr'
      have htop : Tendsto (fun p : ℕ => (p:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      filter_upwards [hthr.eventually (gt_mem_nhds hu), htop.eventually_ge_atTop u,
        eventually_ge_atTop 2] with p h1 h2 h3
      have hv := (P70.units_positive p h3).2
      rw [J, indicator_of_mem]
      · rfl
      · refine ⟨h1, h2.trans ?_⟩
        rw [mul_div_assoc, cc, c_ratio]
        exact le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))

theorem ratio_limit (hd : CriticalFK.S03.U3_criticalDisk) (h : CriticalFK.S03.U3_endpoint)
    {lam : ℝ} (hl : 0 < lam) :
    Tendsto (fun p => F p (nearCritical lam p)/F p X) atTop
      (𝓝 (∫ u in Ioi (densityThreshold lam), exp (-u)*sqrt (u^2-densityThreshold lam^2))) := by
  have hc := P77.cStar_pos
  have hπ := pi_pos
  obtain ⟨eps, x₀, he, _, hx₀, hgap⟩ := h.2.2.2.2.2.2.1
  have hgap' : ∀ᶠ p in atTop, |(cut lam p).left| ≤ (1-min eps (1/2))*cStar := by
    filter_upwards [(near_tendsto hl).eventually (Ioo_mem_nhdsLT hx₀)] with p hp
    refine (hgap _ hp).trans ?_
    gcongr
    exact min_le_left _ _
  have he0 : 0 < min eps (1/2) := lt_min he (by norm_num)
  have he1 : min eps (1/2) ≤ 1/2 := min_le_right _ _
  have hpow := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
    (r := 1-min eps (1/2)) (by rw [abs_lt]; constructor <;> linarith)
  have hneg : Tendsto (fun p : ℕ => negPart lam p*((p:ℝ)^2/(8*log p))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hpow
    filter_upwards [hgap', eventually_ge_atTop 2, log_nat_atTop.eventually_ge_atTop 1]
      with p h1 h2 h3
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), mul_comm]
    apply mul_le_mul _ (negPart_bound (good h hl h2) (by linarith) h1) (abs_nonneg _)
      (by positivity)
    exact div_le_self (by positivity) (by linarith)
  have hnum := hneg.add (J_integral_limit h hl)
  rw [zero_add] at hnum
  have hq := (hnum.div hd.2.1 one_ne_zero).mul_const (π^2)
  have hI : (∫ u in Ioi (densityThreshold lam),
      exp (-u)*(sqrt (u^2-densityThreshold lam^2)/π^2))/1*π^2 =
      ∫ u in Ioi (densityThreshold lam), exp (-u)*sqrt (u^2-densityThreshold lam^2) := by
    rw [div_one, ← integral_mul_const]
    congr 1
    ext u
    field_simp
  rw [hI] at hq
  apply hq.congr'
  filter_upwards [eventually_ge_atTop 2] with p hp
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hlog := log_pos hp1
  have hf := (hd.1 p).2.2
  have hfe : F p X = f p*cStar^p := by
    unfold f
    rw [zpow_neg, zpow_natCast]
    field_simp
  have hs := moment_split hp (good h hl hp)
  rw [div_eq_iff (by positivity)] at hs
  rw [hfe, hs]
  simp only [Pi.div_apply]
  field_simp

end CriticalFK.P81
