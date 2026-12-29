import CriticalFK.P456Ident

/-! # P456. The lengths of the pieces have the density `n₁` -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (IsCauchySide EStar HasExponent Masses)

variable {μ : Measure SP} {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ}

lemma LT_ne_zero (hμ : IsCauchySide μ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) : LT μ α β ≠ 0 := by
  rcases eq_or_lt_of_le hα with h | h
  · rw [← h]; exact (LT_zero_pos hμ hβ).1
  · intro h0
    have := LT_eq hμ (β := β) h
    rw [h0, mul_zero, mul_zero, add_zero] at this
    exact (LT_zero_pos hμ hβ).1 this

lemma LT_ne_top (hμ : IsCauchySide μ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) : LT μ α β ≠ ⊤ := by
  rcases eq_or_lt_of_le hα with h | h
  · rw [← h]; exact (LT_zero_pos hμ hβ).2
  · exact ne_top_of_le_ne_top (LT_zero_pos hμ hβ).2 (le_of_le_of_eq le_self_add (LT_eq hμ h).symm)

lemma meas_LT (hμ : IsCauchySide μ) (β : ℝ) : Measurable fun α => LT μ α β := by
  have := sf_BB hμ
  exact Measurable.lintegral_prod_right' (f := fun p : ℝ × E => ex2 p.1 β p.2.1) (by unfold ex2; fun_prop)

/-- The exponent of the pieces. -/
def ph (μ : Measure SP) (β α : ℝ) : ℝ := (LT μ α β).toReal⁻¹

lemma ph_pos (hμ : IsCauchySide μ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) : 0 < ph μ β α :=
  inv_pos.2 (ENNReal.toReal_pos (LT_ne_zero hμ hα hβ) (LT_ne_top hμ hα hβ))

lemma ph_zero (hμ : IsCauchySide μ) {β : ℝ} (hβ : 0 < β) : ph μ β 0 = Real.sqrt β := by
  have h := congrArg ENNReal.toReal (LT_sq hμ hβ)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  have h1 : (LT μ 0 β).toReal = Real.sqrt (1 / β) := by
    rw [← h, Real.sqrt_mul_self ENNReal.toReal_nonneg]
  rw [ph, h1, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_inv]

theorem ph_EStar (hμ : IsCauchySide μ) {β : ℝ} (hβ : 0 < β) : EStar (1 / Real.pi) (ph μ β) := by
  intro α hα
  have h0 := LT_zero_pos hμ hβ
  have h1 := LT_ne_zero hμ hα.le hβ
  have h2 := LT_ne_top hμ hα.le hβ
  have he := LT_eq hμ (β := β) hα
  have hJ : JJ μ α β ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.top_mul h1, ENNReal.mul_top h0.1, add_top] at he
    exact h0.2 he
  have hm := meas_LT hμ β
  have hJe := JJ_eq hμ (β := β) hα
  set f : ℝ → ℝ := fun x => (LT μ x β).toReal with hf
  have hfm : Measurable f := hm.ennreal_toReal
  have e1 : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (1 / Real.pi * (α / (x + α))) * LT μ x β = ENNReal.ofReal (1 / Real.pi * α * (1 / ((x + α) * ph μ β x))) := by
    intro x hx
    have hx' : (0 : ℝ) < x := hx
    have h3 : LT μ x β = ENNReal.ofReal (f x) := (ENNReal.ofReal_toReal (LT_ne_top hμ hx'.le hβ)).symm
    have h4 : 0 < f x := ENNReal.toReal_pos (LT_ne_zero hμ hx'.le hβ) (LT_ne_top hμ hx'.le hβ)
    rw [h3, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change _ = 1 / Real.pi * α * (1 / ((x + α) * (f x)⁻¹))
    field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioi e1] at hJe
  have hgm : Measurable fun x : ℝ => 1 / Real.pi * α * (1 / ((x + α) * ph μ β x)) :=
    measurable_const.mul (measurable_const.div ((measurable_id.add_const α).mul hfm.inv))
  have hg0 : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ 1 / Real.pi * α * (1 / ((x + α) * ph μ β x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : (0 : ℝ) < x := hx
    have := ph_pos hμ hx'.le hβ
    positivity
  have hi : IntegrableOn (fun x : ℝ => 1 / Real.pi * α * (1 / ((x + α) * ph μ β x))) (Ioi 0) := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hg0, ← hJe]
    exact hJ.lt_top
  have hk : 1 / Real.pi * α ≠ 0 := by positivity
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.2 hk) _).1 hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hg0, integral_const_mul] at hJe
  have hJr : (JJ μ α β).toReal = 1 / Real.pi * α * ∫ x in Ioi (0 : ℝ), 1 / ((x + α) * ph μ β x) := by
    rw [hJe, ENNReal.toReal_ofReal]
    rw [← integral_const_mul]
    exact integral_nonneg_of_ae hg0
  rw [← hJr]
  have h5 := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add h2 (ENNReal.mul_ne_top h0.2 (ENNReal.mul_ne_top hJ h2)), ENNReal.toReal_mul, ENNReal.toReal_mul] at h5
  have p0 : 0 < (LT μ 0 β).toReal := ENNReal.toReal_pos h0.1 h0.2
  have p1 : 0 < (LT μ α β).toReal := ENNReal.toReal_pos h1 h2
  change (LT μ α β).toReal⁻¹ = (LT μ 0 β).toReal⁻¹ + _
  field_simp
  linarith

/-- The constant. -/
def kc (c : ℝ) : ℝ := Real.sqrt (Real.pi * c)
lemma kc_pos (hc : 0 < c) : 0 < kc c := Real.sqrt_pos.2 (by positivity)
lemma kc_sq (hc : 0 < c) : kc c * kc c = Real.pi * c := Real.mul_self_sqrt (by positivity)

/-- The transform of the lengths is that of `n₁`. -/
theorem LT_n1 (h1 : S42.Q10_exponent) (h2 : S42.Q10_unique) (hμ : IsCauchySide μ) (hm : Masses n1 n3 c) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    LT μ α β = ENNReal.ofReal (kc c) * ∫⁻ a in Ioi 0, ∫⁻ b in Ioi 0, ENNReal.ofReal (Real.exp (-(α * a + β * b))) * n1 a b := by
  obtain ⟨Φ, hΦm, hΦ, hs, -, hE, h0⟩ := h1 n1 n3 c hm
  have hk := kc_pos hm.pos
  have hkk := kc_sq hm.pos
  have hpos : ∀ x, 0 ≤ x → 0 < Φ β x := fun x hx => (hΦ β x hβ.le hx (by linarith)).1
  have hE' : EStar (1 / Real.pi) fun x => Φ β x / kc c := by
    intro x hx
    obtain ⟨i1, i2⟩ := hE β hβ x hx
    have e : (fun y : ℝ => 1 / ((y + x) * (Φ β y / kc c))) = fun y => kc c * (1 / ((y + x) * Φ β y)) := by
      funext y
      rw [mul_div_assoc', one_div_div, mul_one_div]
    refine ⟨by rw [e]; exact i1.const_mul _, ?_⟩
    rw [e, integral_const_mul]
    dsimp only
    rw [i2, add_div]
    congr 1
    rw [div_eq_iff hk.ne']
    have : 1 / Real.pi * x * (kc c * ∫ y in Ioi (0 : ℝ), 1 / ((y + x) * Φ β y)) * kc c = 1 / Real.pi * x * (kc c * kc c) * ∫ y in Ioi (0 : ℝ), 1 / ((y + x) * Φ β y) := by ring
    rw [this, hkk]
    field_simp
  have hu := h2 (1 / Real.pi) (ph μ β) (fun x => Φ β x / kc c) (by positivity) ((meas_LT hμ β).ennreal_toReal.inv)
    ((hΦm.comp (measurable_const.prodMk measurable_id)).div_const _) (fun x hx => ph_pos hμ hx hβ) (fun x hx => div_pos (hpos x hx) hk)
    (ph_EStar hμ hβ) hE' (by
      rw [ph_zero hμ hβ]
      rw [h0 β hβ, eq_div_iff hk.ne', kc, ← Real.sqrt_mul hβ.le, mul_comm]) (mem_Ici.2 hα)
  have h3 : LT μ α β = ENNReal.ofReal (kc c / Φ β α) := by
    rw [← ENNReal.ofReal_toReal (LT_ne_top hμ hα hβ)]
    congr 1
    have h4 : (LT μ α β).toReal⁻¹ = Φ β α / kc c := hu
    rw [← inv_inv (LT μ α β).toReal, h4, inv_div]
  rw [(hΦ α β hα hβ.le (by linarith)).2.2, h3, hs α β hα hβ.le (by linarith), ← ENNReal.ofReal_mul hk.le, div_eq_mul_inv]

/-- **The law of the lengths** of the pieces. -/
theorem len_law (h1 : S42.Q10_exponent) (h2 : S42.Q10_unique) (hμ : IsCauchySide μ) (hm : Masses n1 n3 c) {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ e, G e.1 ∂BB μ = ENNReal.ofReal (kc c) * ∫⁻ p in S41.quadrant, n1 p.1 p.2 * G p := by
  set ν : Measure (ℝ × ℝ) := ENNReal.ofReal (kc c) • (volume.restrict S41.quadrant).withDensity fun p => n1 p.1 p.2 with hν
  have hlν : ∀ {G : ℝ × ℝ → ℝ≥0∞}, Measurable G → ∫⁻ p, G p ∂ν = ENNReal.ofReal (kc c) * ∫⁻ p in S41.quadrant, n1 p.1 p.2 * G p := fun {G} hG => by
    rw [hν, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hm.meas1 hG]; rfl
  have hL : ∀ {α β : ℝ}, 0 ≤ α → 0 < β → ∫⁻ p, ex2 α β p ∂(BB μ).map Prod.fst = ∫⁻ p, ex2 α β p ∂ν := by
    intro α β hα hβ
    rw [lintegral_map (meas_ex2 α β) measurable_fst, hlν (meas_ex2 α β)]
    refine (LT_n1 h1 h2 hμ hm hα hβ).trans ?_
    congr 1
    rw [S41.quadrant, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine Eq.trans ?_ (lintegral_prod _ (hm.meas1.mul (meas_ex2 α β)).aemeasurable).symm
    exact lintegral_congr fun a => lintegral_congr fun b => mul_comm _ _
  have hw : ∀ (ρ : Measure (ℝ × ℝ)), ∫⁻ p, ex2 1 1 p ∂ρ ≠ ⊤ → IsFiniteMeasure (ρ.withDensity (ex2 1 1)) := fun ρ h => isFiniteMeasure_withDensity h
  have f1 : ∫⁻ p, ex2 1 1 p ∂(BB μ).map Prod.fst ≠ ⊤ := by
    rw [lintegral_map (meas_ex2 1 1) measurable_fst]; exact LT_ne_top hμ zero_le_one one_pos
  have g1 := hw _ f1
  have g2 := hw ν (by rw [← hL zero_le_one one_pos]; exact f1)
  have q1 : ∀ᵐ p ∂(BB μ).map Prod.fst, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
    have hS : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_const measurable_snd)
    exact (ae_map_iff measurable_fst.aemeasurable hS).2 ((ae_GE hμ).mono fun e he => ⟨he.pa.le, he.pT.le⟩)
  have q2 : ∀ᵐ p ∂ν, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
    refine Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le ?_) _
    exact (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun p hp => ⟨le_of_lt hp.1, le_of_lt hp.2⟩
  have key : ((BB μ).map Prod.fst).withDensity (ex2 1 1) = ν.withDensity (ex2 1 1) := by
    refine CriticalCase.Prob.measure_eq_of_lintegral_exp_neg_eq₂ ((withDensity_absolutelyContinuous _ _).ae_le q1)
      ((withDensity_absolutelyContinuous _ _).ae_le q2) fun m n => ?_
    have e : ∀ ρ : Measure (ℝ × ℝ), ∫⁻ x, ENNReal.ofReal (Real.exp (-(m * x.1 + n * x.2))) ∂ρ.withDensity (ex2 1 1) = ∫⁻ x, ex2 (m + 1) (n + 1) x ∂ρ := by
      intro ρ
      refine (lintegral_withDensity_eq_lintegral_mul _ (meas_ex2 1 1) (meas_ex2 m n)).trans (lintegral_congr fun x => ?_)
      simp only [Pi.mul_apply, ex2]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    rw [e, e]
    exact hL (by positivity) (by positivity)
  have back : ∀ ρ : Measure (ℝ × ℝ), ∫⁻ p, G p ∂ρ = ∫⁻ p, ex2 (-1) (-1) p * G p ∂ρ.withDensity (ex2 1 1) := by
    intro ρ
    refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul _ (meas_ex2 1 1) ((meas_ex2 _ _).mul hG)).symm
    refine lintegral_congr fun p => ?_
    simp only [Pi.mul_apply, ex2]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show -(1 * p.1 + 1 * p.2) + -(-1 * p.1 + -1 * p.2) = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  rw [← lintegral_map hG measurable_fst, ← hlν hG, back, back ν, key]

end CriticalFK.P456
