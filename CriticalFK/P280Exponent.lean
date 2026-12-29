import CriticalFK.P280Density
import MoT.S04J0
import MoT.POIA

/-! P280, 10: `Q3_exponent`. The exponent is finite and positive by the densities of the two lengths; the chain is a Poisson process, so
its Laplace transform up to the label `u` is `exp(-uΦ)`. Used: `Q3_chain` (finite lengths, honest density of the chain). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.POIA
open scoped ENNReal NNReal
namespace CriticalFK.P280
open CriticalFK.S41

theorem near_two' : Near 2 := ⟨by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3], le_rfl⟩
theorem bead_two : beadWeight 2 = 3 := by norm_num [beadWeight]
theorem chain_two : chainWeight 2 = 1 := by norm_num [chainWeight]
theorem rate_three : rate 2 (beadWeight 2) = 1 / 2 := by norm_num [rate, wedgeDrift, beadWeight]

/-- Integrals over the quadrant. -/
theorem quad_lint {X : Type} [MeasurableSpace X] {M : Measure X} {ℓ : X → ℝ × ℝ} (hℓ : Measurable ℓ) {n : ℝ × ℝ → ℝ≥0∞} (hn : Measurable n)
    (h : M.map ℓ = (volume.restrict quadrant).withDensity n) {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G (ℓ x) ∂M = ∫⁻ a in Ioi 0, ∫⁻ b in Ioi 0, G (a, b) * n (a, b) := by
  rw [← lintegral_map hG hℓ, h, lintegral_withDensity_eq_lintegral_mul _ hn hG, quad_prod, lintegral_prod _ (hn.mul hG).aemeasurable]
  simp only [Pi.mul_apply, mul_comm]

/-! ## The exponent is finite -/

theorem sub_nexp_add (x y : ℝ≥0∞) : 1 - nexp (x + y) ≤ (1 - nexp x) + (1 - nexp y) := by
  rw [nexp_add, tsub_le_iff_right]
  have hx := nexp_le_one x
  have hy := nexp_le_one y
  calc (1 : ℝ≥0∞) = (1 - nexp x) + nexp x * 1 := by rw [mul_one, tsub_add_cancel_of_le hx]
    _ = (1 - nexp x) + nexp x * ((1 - nexp y) + nexp y) := by rw [tsub_add_cancel_of_le hy]
    _ = (1 - nexp x) + (nexp x * (1 - nexp y) + nexp x * nexp y) := by rw [mul_add]
    _ ≤ (1 - nexp x) + (1 * (1 - nexp y) + nexp x * nexp y) := by gcongr
    _ = _ := by rw [one_mul, add_assoc]

theorem level_fin {α : ℝ} (hα : 0 ≤ α) :
    ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (2 / 2 * l ^ (-1 - 1 / 2 : ℝ)) * (1 - nexp (ENNReal.ofReal α * ENNReal.ofReal l)) < ⊤ := by
  have h1 : ∫⁻ l in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 / 2 * l ^ (-1 - 1 / 2 : ℝ)) * (1 - nexp (ENNReal.ofReal α * ENNReal.ofReal l)) < ⊤ := by
    have hi : IntegrableOn (fun l : ℝ => α * l ^ (-(1 / 2) : ℝ)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul α
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun l hl => ?_) hi.lintegral_lt_top
    have hl0 : 0 < l := hl.1
    calc ENNReal.ofReal (2 / 2 * l ^ (-1 - 1 / 2 : ℝ)) * (1 - nexp (ENNReal.ofReal α * ENNReal.ofReal l))
        ≤ ENNReal.ofReal (2 / 2 * l ^ (-1 - 1 / 2 : ℝ)) * (ENNReal.ofReal α * ENNReal.ofReal l) := by gcongr; exact one_sub_nexp_le _
      _ = ENNReal.ofReal (α * l ^ (-(1 / 2) : ℝ)) := by
        rw [← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have e : l ^ (-(1 / 2) : ℝ) = l ^ (-1 - 1 / 2 : ℝ) * l := by
          rw [show (-(1 / 2) : ℝ) = (-1 - 1 / 2) + 1 by norm_num, Real.rpow_add hl0, Real.rpow_one]
        rw [e]; ring
  have h2 : ∫⁻ l in Ioi (1 : ℝ), ENNReal.ofReal (2 / 2 * l ^ (-1 - 1 / 2 : ℝ)) * (1 - nexp (ENNReal.ofReal α * ENNReal.ofReal l)) < ⊤ := by
    have hi : IntegrableOn (fun l : ℝ => 2 / 2 * l ^ (-1 - 1 / 2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun l _ => ?_) hi.lintegral_lt_top
    exact mul_le_of_le_one_right' (one_sub_nexp_le_one _)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  exact (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨h1, h2⟩)

theorem side_fin {α : ℝ} (hα : 0 ≤ α) (s : Side) : ∫⁻ h, (1 - nexp (ENNReal.ofReal α * len 2 s h)) ∂D3 < ⊤ := by
  have hW : BeadW beadWeight := Or.inr rfl
  have mF : Measurable fun h : HField => 1 - nexp (ENNReal.ofReal α * len 2 s h) :=
    measurable_const.sub (measurable_nexp.comp ((measurable_len 2 s).const_mul _))
  have h := lint_bead hW near_two' s mF
  rw [bead_two] at h
  have hr : rate 2 3 = 1 / 2 := by rw [← bead_two]; exact rate_three
  have hmom := len_moment hW near_two' s
  rw [bead_two, hr] at hmom
  unfold D3
  rw [h, hr]
  have e : ∀ᵐ ω ∂noise, ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (2 / 2 * l ^ (-1 - 1 / 2 : ℝ)) * (len 2 s (beadShape 2 3 ω) ^ (1 / 2 : ℝ) *
      (1 - nexp (ENNReal.ofReal α * len 2 s (setLen 2 s l (beadShape 2 3 ω))))) = len 2 s (beadShape 2 3 ω) ^ (1 / 2 : ℝ) *
      ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (2 / 2 * l ^ (-1 - 1 / 2 : ℝ)) * (1 - nexp (ENNReal.ofReal α * ENNReal.ofReal l)) := by
    have hfine := fine_ae hW near_two'
    rw [bead_two] at hfine
    refine hfine.mono fun ω hω => ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hω.fin s).ne).ne]
    refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
    try simp only
    rw [len_setLen_self two_pos (hω.pos s) (hω.fin s) hl]
    ring
  rw [lintegral_congr_ae e, lintegral_mul_const' _ _ (level_fin hα).ne]
  exact ENNReal.mul_lt_top hmom (level_fin hα)

/-- The weighted sum of the two lengths. -/
def both (α β : ℝ) (x y : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal α * x + ENNReal.ofReal β * y

theorem nexp_both {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {x y : ℝ≥0∞} (hx : x < ⊤) (hy : y < ⊤) :
    nexp (both α β x y) = ENNReal.ofReal (Real.exp (-(α * x.toReal + β * y.toReal))) := by
  have h1 : ENNReal.ofReal α * x ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx.ne
  have h2 : ENNReal.ofReal β * y ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy.ne
  rw [both, nexp_of_ne_top (ENNReal.add_ne_top.2 ⟨h1, h2⟩), ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hα, ENNReal.toReal_ofReal hβ]

/-- The exponent. -/
def expo (α β : ℝ) : ℝ≥0∞ := ∫⁻ h, (1 - nexp (both α β (len 2 .left h) (len 2 .right h))) ∂D3

theorem expo_fin {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) : expo α β < ⊤ := by
  have mF : ∀ (a : ℝ) (s : Side), Measurable fun h : HField => 1 - nexp (ENNReal.ofReal a * len 2 s h) := fun a s =>
    measurable_const.sub (measurable_nexp.comp ((measurable_len 2 s).const_mul _))
  refine (lintegral_mono fun h => sub_nexp_add _ _).trans_lt ?_
  rw [lintegral_add_left (mF α .left)]
  exact ENNReal.add_lt_top.2 ⟨side_fin hα _, side_fin hβ _⟩

/-! ## Measurability of chains -/

theorem measurable_lab (n : ℕ) : Measurable fun r : RawChain HField => lab r n := by
  have e : (fun r : RawChain HField => lab r n) = fun r => (r n).elim 0 Prod.fst := by
    funext r; unfold lab; cases r n <;> simp
  rw [e]
  exact (S04J0.measurable_elim 0 measurable_fst).comp (measurable_pi_apply n)

theorem measurable_upTo : Measurable fun p : ℝ × RawChain HField => upTo p.1 p.2 :=
  measurable_pi_iff.2 fun n => Measurable.ite (measurableSet_le ((measurable_lab n).comp measurable_snd) measurable_fst)
    ((measurable_pi_apply n).comp measurable_snd) measurable_const

theorem measurable_chainLen (γ : ℝ) (s : Side) : Measurable (chainLen γ s) :=
  Measurable.tsum fun n => (S04J0.measurable_elim 0 ((measurable_len γ s).comp measurable_snd)).comp (measurable_pi_apply n)

theorem measurable_chainLens (γ : ℝ) : Measurable (chainLens γ) :=
  (measurable_chainLen γ .left).ennreal_toReal.prodMk (measurable_chainLen γ .right).ennreal_toReal

theorem measurable_both (α β : ℝ) : Measurable fun h : HField => both α β (len 2 .left h) (len 2 .right h) :=
  ((measurable_len 2 _).const_mul _).add ((measurable_len 2 _).const_mul _)

/-! ## The chain up to one label -/

theorem point_both (α β u : ℝ) (r : RawChain HField) :
    ∫⁻ q, (if q.1 ≤ u then both α β (len 2 .left q.2) (len 2 .right q.2) else 0) ∂pointMeasure r =
      both α β (chainLen 2 .left (upTo u r)) (chainLen 2 .right (upTo u r)) := by
  have mf : Measurable fun q : ℝ × HField => if q.1 ≤ u then both α β (len 2 .left q.2) (len 2 .right q.2) else 0 :=
    Measurable.ite (measurableSet_le measurable_fst measurable_const) ((measurable_both α β).comp measurable_snd) measurable_const
  rw [S04J0.lintegral_pointMeasure _ mf]
  unfold both chainLen
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  unfold upTo
  cases h : r n with
  | none => simp
  | some q =>
    rw [show lab r n = q.1 by simp [lab, h]]
    by_cases h' : q.1 ≤ u <;> simp [h']

theorem bead_sf : SigmaFinite (beadLaw 2 (2 ^ 2 - 1)) := by
  rw [show (2 : ℝ) ^ 2 - 1 = beadWeight 2 by norm_num [beadWeight]]
  obtain ⟨h1, h2, -⟩ := Q3_density_of beadWeight (Or.inr rfl) 2 near_two'
  have h3 : SigmaFinite ((beadLaw 2 (beadWeight 2)).map (sideLens 2)) := by
    rw [h1]; exact SigmaFinite.withDensity_of_ne_top (h2.mono fun p hp => hp.2.1.ne)
  exact SigmaFinite.of_map _ (measurable_sideLens 2).aemeasurable h3

theorem laplace_upTo (α β u : ℝ) :
    ∫⁻ r, nexp (both α β (chainLen 2 .left (upTo u r)) (chainLen 2 .right (upTo u r))) ∂chainLaw 2 1 = nexp (ENNReal.ofReal u * expo α β) := by
  have hsf := bead_sf
  have mf : Measurable fun q : ℝ × HField => if q.1 ≤ u then both α β (len 2 .left q.2) (len 2 .right q.2) else 0 :=
    Measurable.ite (measurableSet_le measurable_fst measurable_const) ((measurable_both α β).comp measurable_snd) measurable_const
  have h := POIA.laplace (GEN.isPoisson_poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (beadLaw 2 (2 ^ 2 - 1)))) mf
  simp only [point_both] at h
  unfold chainLaw
  rw [h]
  congr 1
  have m1 : Measurable fun q : ℝ × HField => 1 - nexp (if q.1 ≤ u then both α β (len 2 .left q.2) (len 2 .right q.2) else 0) :=
    measurable_const.sub (measurable_nexp.comp mf)
  rw [lintegral_prod _ m1.aemeasurable]
  have e : ∀ x : ℝ, ∫⁻ h, (1 - nexp (if x ≤ u then both α β (len 2 .left h) (len 2 .right h) else 0)) ∂beadLaw 2 (2 ^ 2 - 1) =
      (Iic u).indicator (fun _ => expo α β) x := fun x => by
    by_cases hx : x ≤ u
    · rw [indicator_of_mem (mem_Iic.2 hx)]
      simp only [hx, ite_true]
      rw [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num]; rfl
    · rw [indicator_of_notMem (show x ∉ Iic u from hx)]
      simp [hx]
  simp only [e]
  rw [lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Real.volume_Ioc, sub_zero, mul_comm]

theorem int_exp {Φ : ℝ} (hΦ : 0 < Φ) : ∫⁻ u in Ioi (0 : ℝ), nexp (ENNReal.ofReal u * ENNReal.ofReal Φ) = ENNReal.ofReal Φ⁻¹ := by
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.2 hΦ) 0
  have h := integral_exp_mul_Ioi (neg_lt_zero.2 hΦ) 0
  rw [show Φ⁻¹ = -Real.exp (-Φ * 0) / -Φ by rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div], ← h,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : (0 : ℝ) < u := hu
  try simp only
  rw [← ENNReal.ofReal_mul hu0.le, nexp_ofReal (by positivity)]
  congr 2; ring

/-! ## The theorem -/

theorem Q3_exponent_of (hc : CriticalFK.S41.Q3_chain) : CriticalFK.S41.Q3_exponent := by
  intro α β hα hβ hαβ
  obtain ⟨d1, d2, -⟩ := Q3_density_of beadWeight (Or.inr rfl) 2 near_two'
  rw [bead_two] at d1 d2
  obtain ⟨c1, -, -, -, c5, -⟩ := hc 2 near_two'
  rw [chain_two] at c1 c5
  have hfin := expo_fin hα hβ
  have mE : Measurable fun p : ℝ × ℝ => Real.exp (-(α * p.1 + β * p.2)) := by fun_prop
  have mE1 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 - Real.exp (-(α * p.1 + β * p.2))) := (measurable_const.sub mE).ennreal_ofReal
  -- the first formula
  have hquad : ∀ᵐ h ∂D3, sideLens 2 h ∈ quadrant := by
    refine ae_of_ae_map (measurable_sideLens 2).aemeasurable ?_
    show ∀ᵐ p ∂(beadLaw 2 3).map (sideLens 2), p ∈ quadrant
    rw [d1]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_quadrant)
  have f1 : ∫⁻ h, ENNReal.ofReal (1 - Real.exp (-(α * (sideLens 2 h).1 + β * (sideLens 2 h).2))) ∂D3 = expo α β := by
    refine lintegral_congr_ae (hquad.mono fun h hh => ?_)
    have h1 : len 2 .left h < ⊤ := (ENNReal.toReal_pos_iff.1 hh.1).2
    have h2 : len 2 .right h < ⊤ := (ENNReal.toReal_pos_iff.1 hh.2).2
    try simp only
    rw [nexp_both hα hβ h1 h2, ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
    rfl
  have f3 := quad_lint (measurable_sideLens 2) (Measure.measurable_rnDeriv _ _) d1 mE1
  -- positive
  have hpos : expo α β ≠ 0 := by
    intro h0
    have h1 : ∫⁻ p in quadrant, beadDensity 2 3 p * ENNReal.ofReal (1 - Real.exp (-(α * p.1 + β * p.2))) = 0 := by
      have h2 := lintegral_withDensity_eq_lintegral_mul (volume.restrict quadrant) (f := beadDensity 2 3) (Measure.measurable_rnDeriv _ _) mE1
      rw [← d1, lintegral_map mE1 (measurable_sideLens 2)] at h2
      exact h2.symm.trans (f1.trans h0)
    have mP : Measurable fun p : ℝ × ℝ => beadDensity 2 3 p * ENNReal.ofReal (1 - Real.exp (-(α * p.1 + β * p.2))) :=
      (Measure.measurable_rnDeriv _ _).mul mE1
    rw [lintegral_eq_zero_iff mP] at h1
    have h3 : (volume : Measure (ℝ × ℝ)).restrict quadrant ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]
      exact ((isOpen_Ioi.prod isOpen_Ioi).measure_pos volume ⟨(1, 1), by simp⟩).ne'
    have : NeBot (ae ((volume : Measure (ℝ × ℝ)).restrict quadrant)) := ae_neBot.2 h3
    obtain ⟨p, h4, h5, h6⟩ := (h1.and (d2.and (ae_restrict_mem measurableSet_quadrant))).exists
    refine (mul_ne_zero h5.1.ne' (ENNReal.ofReal_pos.2 ?_).ne') h4
    have p1 : 0 < p.1 := h6.1
    have p2 : 0 < p.2 := h6.2
    have h7 : 0 < α * p.1 + β * p.2 := by
      rcases hα.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos h p1) (mul_nonneg hβ p2.le)
      · have : 0 < β := by rw [← h, zero_add] at hαβ; exact hαβ
        exact add_pos_of_nonneg_of_pos (mul_nonneg hα p1.le) (mul_pos this p2)
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hE : ENNReal.ofReal (expo α β).toReal = expo α β := ENNReal.ofReal_toReal hfin.ne
  have hΦ : 0 < (expo α β).toReal := ENNReal.toReal_pos hpos hfin.ne
  -- the second formula
  have f2 : ∫⁻ r, ENNReal.ofReal (Real.exp (-(α * (chainLens 2 r).1 + β * (chainLens 2 r).2))) ∂D1 = ENNReal.ofReal (expo α β).toReal⁻¹ := by
    have h1 : ∫⁻ r, ENNReal.ofReal (Real.exp (-(α * (chainLens 2 r).1 + β * (chainLens 2 r).2))) ∂D1 =
        ∫⁻ r, nexp (both α β (chainLen 2 .left r) (chainLen 2 .right r)) ∂D1 := by
      refine lintegral_congr_ae (c1.mono fun r hr => ?_)
      try simp only
      rw [nexp_both hα hβ (hr.1.2.1 _) (hr.1.2.1 _)]
      rfl
    have mG : Measurable fun r : RawChain HField => nexp (both α β (chainLen 2 .left r) (chainLen 2 .right r)) :=
      measurable_nexp.comp (((measurable_chainLen 2 _).const_mul _).add ((measurable_chainLen 2 _).const_mul _))
    have mU : Measurable fun p : ℝ × RawChain HField =>
        nexp (both α β (chainLen 2 .left (upTo p.1 p.2)) (chainLen 2 .right (upTo p.1 p.2))) := mG.comp measurable_upTo
    rw [h1]
    unfold D1 chainUpTo
    rw [lintegral_map mG measurable_upTo, lintegral_prod _ mU.aemeasurable, ← int_exp hΦ, hE]
    exact setLIntegral_congr_fun measurableSet_Ioi fun u _ => laplace_upTo α β u
  have f4 := quad_lint (measurable_chainLens 2) (Measure.measurable_rnDeriv _ _) c5 mE.ennreal_ofReal
  refine ⟨(expo α β).toReal, hΦ, ?_, f2, ?_, ?_⟩
  · rw [hE]; exact f1
  · rw [hE]; exact f3.symm.trans f1
  · exact f4.symm.trans f2

end CriticalFK.P280
