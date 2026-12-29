import CriticalFK.S20DefsEntropy

/-! P1399: the cost of an extension of a reading on countable spaces, and the
linearized logarithm which replaces the chain rule for lists. -/
noncomputable section
open MeasureTheory Set Filter InformationTheory
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P1399

/-- `log (1+a)` with the value infinity at infinity. -/
def lg (a : ℝ≥0∞) : ℝ≥0∞ := if a = ∞ then ∞ else ENNReal.ofReal (Real.log (1 + a.toReal))

theorem sum_lg {I : Type*} (S : Finset I) (a : I → ℝ≥0∞) {K : ℝ} (hK : 0 ≤ K) :
    ∑ i ∈ S, lg (a i) ≤ ENNReal.ofReal K + ENNReal.ofReal (Real.exp (-K)) * ∏ i ∈ S, (1 + a i) := by
  by_cases h : ∃ i ∈ S, a i = ∞
  · obtain ⟨i, hi, hai⟩ := h
    have h1 : ∏ i ∈ S, (1 + a i) = ∞ := by
      rw [← Finset.mul_prod_erase S _ hi, hai, add_top]
      refine ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
      exact (lt_of_lt_of_le one_pos le_self_add).ne'
    rw [h1, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', add_top]
    exact le_top
  · push Not at h
    have h1 : ∀ i ∈ S, lg (a i) = ENNReal.ofReal (Real.log (1 + (a i).toReal)) := fun i hi => by
      simp [lg, h i hi]
    have hp : ∀ i, 0 < 1 + (a i).toReal := fun i => by positivity
    have h2 : ∏ i ∈ S, (1 + a i) = ENNReal.ofReal (∏ i ∈ S, (1 + (a i).toReal)) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ => (hp i).le]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal (h i hi)]
    have hz : 0 < ∏ i ∈ S, (1 + (a i).toReal) := Finset.prod_pos fun i _ => hp i
    rw [Finset.sum_congr rfl h1, ← ENNReal.ofReal_sum_of_nonneg fun i _ =>
        Real.log_nonneg (by linarith [(ENNReal.toReal_nonneg : 0 ≤ (a i).toReal)]),
      ← Real.log_prod fun i _ => (hp i).ne', h2, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add hK (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos (-K)) hz)
    rw [Real.log_mul (Real.exp_pos _).ne' hz.ne', Real.log_exp] at h3
    linarith

section ext
variable {X Y : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
  [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Countable Y]

/-- Density of `Q` against the kernel of `P` over the coarser reading `g`. -/
def ratio (Q P : Measure X) (g : X → Y) (x : X) : ℝ≥0∞ :=
  Q {x} * P (g ⁻¹' {g x}) / (Q (g ⁻¹' {g x}) * P {x})

theorem deriv_atom {Q P : Measure X} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (h : Q ≪ P) (x : X) : Q.rnDeriv P x * P {x} = Q {x} := by
  rw [← Measure.setLIntegral_rnDeriv h {x}, lintegral_singleton]

omit [DiscreteMeasurableSpace X] in
theorem ae_atom (Q : Measure X) : ∀ᵐ x ∂Q, Q {x} ≠ 0 := by
  rw [ae_iff_of_countable]; exact fun x h => h

theorem kl_ext (Q P : Measure X) [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (g : X → Y)
    {C : ℝ≥0∞} (hC : C < ∞) (h : ∫⁻ x, lg (ratio Q P g x) ∂Q ≤ C) :
    S20.entropy Q P ≤ S20.entropy (Q.map g) (P.map g) + C := by
  have hg : Measurable g := .of_discrete
  have hQ' : IsProbabilityMeasure (Q.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have hP' : IsProbabilityMeasure (P.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  by_cases htop : S20.entropy (Q.map g) (P.map g) = ∞
  · rw [htop, top_add]; exact le_top
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 htop
  have hm : ∀ (μ : Measure X) x, (μ.map g) {g x} = μ (g ⁻¹' {g x}) := fun μ x =>
    Measure.map_apply hg .of_discrete
  have hfin : ∀ᵐ x ∂Q, lg (ratio Q P g x) < ∞ :=
    ae_lt_top (measurable_of_countable _) (h.trans_lt hC).ne
  have hfib : ∀ x, Q {x} ≤ Q (g ⁻¹' {g x}) := fun x => measure_mono (by simp)
  have key : ∀ᵐ x ∂Q, Q {x} ≠ 0 ∧ P {x} ≠ 0 ∧ Q (g ⁻¹' {g x}) ≠ 0 ∧ P (g ⁻¹' {g x}) ≠ 0 := by
    filter_upwards [hfin, ae_atom Q] with x hx h0
    have h1 : Q (g ⁻¹' {g x}) ≠ 0 := fun h' => h0 (le_antisymm ((hfib x).trans h'.le) zero_le)
    have h2 : P (g ⁻¹' {g x}) ≠ 0 := fun h' => h1 (by
      rw [← hm] at h' ⊢; exact hac h')
    refine ⟨h0, fun h' => ?_, h1, h2⟩
    have : ratio Q P g x = ∞ := by
      rw [ratio, h', mul_zero, ENNReal.div_zero (mul_ne_zero h0 h2)]
    simp [lg, this] at hx
  have hQP : Q ≪ P := by
    refine Measure.AbsolutelyContinuous.mk fun A _ hA => ?_
    have : ∀ᵐ x ∂Q, x ∉ A := key.mono fun x hx hxA =>
      hx.2.1 (measure_mono_null (singleton_subset_iff.2 hxA) hA)
    simpa [ae_iff] using this
  set L : X → ℝ := fun x => Real.log (ratio Q P g x).toReal
  have hllr : ∀ᵐ x ∂Q, llr Q P x = llr (Q.map g) (P.map g) (g x) + L x := by
    filter_upwards [key] with x ⟨h0, h1, h2, h3⟩
    have e1 : Q.rnDeriv P x = Q {x} / P {x} := by
      rw [← deriv_atom hQP x, ENNReal.mul_div_cancel_right h1 (measure_ne_top _ _)]
    have e2 : (Q.map g).rnDeriv (P.map g) (g x) = Q (g ⁻¹' {g x}) / P (g ⁻¹' {g x}) := by
      rw [← hm, ← hm, ← deriv_atom hac (g x),
        ENNReal.mul_div_cancel_right (by rwa [hm]) (measure_ne_top _ _)]
    have p : ∀ {A : Set X} {μ : Measure X} [IsProbabilityMeasure μ], μ A ≠ 0 → 0 < (μ A).toReal :=
      fun h => ENNReal.toReal_pos h (measure_ne_top _ _)
    have p0 := p h0; have p1 := p h1; have p2 := p h2; have p3 := p h3
    simp only [llr, L, e1, e2, ratio, ENNReal.toReal_div, ENNReal.toReal_mul]
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have hinv : ∫⁻ x, (ratio Q P g x)⁻¹ ∂Q ≤ 1 := by
    calc ∫⁻ x, (ratio Q P g x)⁻¹ ∂Q
        ≤ ∫⁻ x, (Q.map g).rnDeriv (P.map g) (g x) ∂P := by
          rw [lintegral_countable', lintegral_countable']
          refine ENNReal.tsum_le_tsum fun x => ?_
          by_cases h0 : Q {x} = 0
          · simp [h0]
          have h1 : Q (g ⁻¹' {g x}) ≠ 0 := fun h' => h0 (le_antisymm ((hfib x).trans h'.le) zero_le)
          have h2 : P (g ⁻¹' {g x}) ≠ 0 := fun h' => h1 (by rw [← hm] at h' ⊢; exact hac h')
          have e2 : (Q.map g).rnDeriv (P.map g) (g x) = Q (g ⁻¹' {g x}) / P (g ⁻¹' {g x}) := by
            rw [← hm, ← hm, ← deriv_atom hac (g x),
              ENNReal.mul_div_cancel_right (by rwa [hm]) (measure_ne_top _ _)]
          rw [e2, ratio, ENNReal.inv_div
            (Or.inr (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)))
            (Or.inr (mul_ne_zero h0 h2))]
          rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl h0) (Or.inl (measure_ne_top _ _)),
            ENNReal.div_eq_inv_mul]
          calc _ = ((Q {x})⁻¹ * Q {x}) * ((P (g ⁻¹' {g x}))⁻¹ * Q (g ⁻¹' {g x}) * P {x}) := by ring
            _ ≤ _ := by rw [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]
      _ = ∫⁻ y, (Q.map g).rnDeriv (P.map g) y ∂P.map g :=
          (lintegral_map (measurable_of_countable _) hg).symm
      _ ≤ (Q.map g) univ := Measure.lintegral_rnDeriv_le
      _ = 1 := measure_univ
  have hrfin : ∀ᵐ x ∂Q, ratio Q P g x ≠ ∞ ∧ ratio Q P g x ≠ 0 := by
    filter_upwards [key] with x ⟨h0, h1, h2, h3⟩
    constructor
    · exact ENNReal.div_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
        (mul_ne_zero h2 h1)
    · exact ENNReal.div_ne_zero.2 ⟨mul_ne_zero h0 h3,
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)⟩
  have i1 : Integrable (fun x => (lg (ratio Q P g x)).toReal) Q :=
    integrable_toReal_of_lintegral_ne_top (measurable_of_countable _).aemeasurable (h.trans_lt hC).ne
  have i2 : Integrable (fun x => ((ratio Q P g x)⁻¹).toReal) Q :=
    integrable_toReal_of_lintegral_ne_top (measurable_of_countable _).aemeasurable
      (hinv.trans_lt ENNReal.one_lt_top).ne
  have hLle : ∀ᵐ x ∂Q, L x ≤ (lg (ratio Q P g x)).toReal := by
    filter_upwards [hrfin] with x ⟨h1, h2⟩
    have hp := ENNReal.toReal_pos h2 h1
    rw [lg, ite_eq_right h1, ENNReal.toReal_ofReal (Real.log_nonneg (by linarith))]
    exact Real.log_le_log hp (by linarith)
  have iL : Integrable L Q := by
    refine (i1.add i2).mono' (measurable_of_countable _).aestronglyMeasurable ?_
    filter_upwards [hrfin, hLle] with x ⟨h1, h2⟩ h3
    have hp := ENNReal.toReal_pos h2 h1
    have h4 := Real.log_le_sub_one_of_pos (inv_pos.2 hp)
    rw [Real.log_inv] at h4
    rw [Real.norm_eq_abs, abs_le, Pi.add_apply, ENNReal.toReal_inv]
    have h5 : 0 ≤ (lg (ratio Q P g x)).toReal := ENNReal.toReal_nonneg
    have h6 : 0 < (ratio Q P g x).toReal⁻¹ := inv_pos.2 hp
    constructor
    · change _ ≤ Real.log _; linarith
    · linarith
  have ig : Integrable (fun x => llr (Q.map g) (P.map g) (g x)) Q :=
    (integrable_map_measure hint.aestronglyMeasurable hg.aemeasurable).1 hint
  have iQ : Integrable (llr Q P) Q := (ig.add iL).congr (hllr.mono fun x hx => hx.symm)
  have hL : ∫ x, L x ∂Q ≤ C.toReal := by
    refine (integral_mono_ae iL i1 hLle).trans ?_
    rw [integral_toReal (measurable_of_countable _).aemeasurable hfin]
    exact ENNReal.toReal_mono hC.ne h
  change klDiv Q P ≤ klDiv (Q.map g) (P.map g) + C
  rw [klDiv_of_ac_of_integrable hQP iQ, klDiv_of_ac_of_integrable hac hint, integral_congr_ae hllr,
    integral_add ig iL, integral_map hg.aemeasurable hint.aestronglyMeasurable]
  simp only [probReal_univ, add_sub_cancel_right]
  refine ENNReal.ofReal_add_le.trans (add_le_add_right ?_ _)
  exact ENNReal.ofReal_le_of_le_toReal hL

end ext
end CriticalFK.P1399
