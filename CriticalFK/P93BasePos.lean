import CriticalFK.P93Copies
import CriticalFK.P93Limit
import CriticalFK.P08Probability
import LQGMetric.Papers.DFGPS.P3_10Moment

/-! The reference mass (middle half of the diameter): one positive
moment, uniformly for parameters near two. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open MoT.S03A9A
open scoped NNReal ENNReal Classical

namespace CriticalFK.P93

variable {x r : ℝ}

/-- **One positive moment of the reference mass, uniformly near two.** -/
theorem base_pos (hC : S04.U4_2_local_chaos) (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∃ γ₀ ∈ Ico (0 : ℝ) 2, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2,
      ∫⁻ T, mass γ x r T (mid x r) ^ s ∂law x r ≤ C := by
  obtain ⟨Y, D, hYm, hYlaw, hDm, hi, hiD, hDf, hb⟩ := two_copies (x := x) hr 1
  obtain ⟨M, hM0, hgood⟩ := P08.exists_good_level hDm hDf
  let c := Real.exp (-(M + 1))
  have hc : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := Real.exp_lt_one_iff.2 (by linarith)
  let A := c⁻¹
  have hA : 1 < A := (one_lt_inv₀ hc).2 hc1
  have hA0 : 0 < A := zero_lt_one.trans hA
  obtain ⟨γ₀, T, hγ₀, hT1, hT⟩ := below_upper (P := law x r) hC (flat_half x r)
    (meas_even (law_gff x r)).aemeasurable (loc_even (law_gff x r))
    (a := x - 3 * r / 4) (b := x + 3 * r / 4) (δ := r / 4) (by linarith) (by linarith)
    (fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩) (ε := ENNReal.ofReal (1 / 2))
    (ENNReal.ofReal_pos.2 (by norm_num))
  obtain ⟨a, C, ha, hC', hpoly⟩ := P08.polynomial_of_contraction hA hT1
  have hsa : min (a / 2) 1 < a := (min_le_left _ _).trans_lt (by linarith)
  have hs0 : 0 < min (a / 2) 1 := lt_min (by linarith) one_pos
  refine ⟨min (a / 2) 1, hs0, min_le_right _ _, γ₀, hγ₀,
    ENNReal.ofReal (LQGMetric.DFGPS.momBd (min (a / 2) 1) a C T),
    ENNReal.ofReal_lt_top, fun γ hγ => ?_⟩
  have hγ2 : γ ∈ Ioo (0 : ℝ) 2 := ⟨hγ₀.1.trans_lt hγ.1, hγ.2⟩
  have hF : Measurable fun T : Fld (ballW x r) => mass γ x r T (mid x r) :=
    measurable_mass γ x r measurableSet_Ioo
  refine LQGMetric.DFGPS.lintegral_rpow_le_of_tail _ _ hs0 hsa hC' hT1
    fun t ht => ?_
  let p : ℝ → ℝ := fun t => (law x r).real {h | ENNReal.ofReal t < mass γ x r h (mid x r)}
  have hp : Antitone p := fun u v huv => measureReal_mono fun h hh =>
    (ENNReal.ofReal_le_ofReal huv).trans_lt hh
  have hpT : p T ≤ 1 / 2 := by
    have hs : mid x r ⊆ Icc (x - 3 * r / 4 + r / 4) (x + 3 * r / 4 - r / 4) :=
      fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have h1 : law x r {h | ENNReal.ofReal T < mass γ x r h (mid x r)} ≤ ENNReal.ofReal (1 / 2) :=
      le_trans (measure_mono fun ω hω => lt_of_lt_of_le hω (measure_mono hs)) (hT γ hγ)
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h2
    exact h2
  have hstep : ∀ u, T ≤ u → p (A * u) ≤ (8 / 9 : ℝ) * p u := by
    intro u hu
    have hu0 : 0 < u := (by norm_num : (0 : ℝ) < 1).trans_le (hT1.trans hu)
    have hAu : T ≤ A * u := hu.trans (le_mul_of_one_le_left hu0.le hA.le)
    have hS : MeasurableSet {h : Fld (ballW x r) | ENNReal.ofReal (A * u) < mass γ x r h (mid x r)} :=
      measurableSet_lt measurable_const hF
    have he : (law x r).real (Y 0 ⁻¹'
        {h | ENNReal.ofReal (A * u) < mass γ x r h (mid x r)}) = p (A * u) := by
      change (law x r _).toReal = _
      rw [← Measure.map_apply (hYm 0) hS, hYlaw 0]
      rfl
    have hcmp := P08.independent_good_event_comparison (hYm 0) (hYm 1) hi
      ((hYlaw 1).trans (hYlaw 0).symm) hiD hS (measurableSet_Iic (a := ENNReal.ofReal (Real.exp M)))
      hgood (A := {h | ENNReal.ofReal u < mass γ x r h (mid x r)}) (by
        filter_upwards [hb γ hγ2 0, hb γ hγ2 1] with h h0 h1 hv hg
        have key : ∀ i, (∃ b : ℝ, 0 < b ∧ ENNReal.ofReal (b ^ (-1 : ℝ)) ≤ D h ∧
            ENNReal.ofReal b * mass γ x r (Y i h) (mid x r) ≤ mass γ x r h (mid x r)) →
            ENNReal.ofReal (A * u) < mass γ x r (Y i h) (mid x r) →
            ENNReal.ofReal u < mass γ x r h (mid x r) := by
          rintro i ⟨b, hb0, hb1, hb2⟩ hv
          have h2 := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos M).le).1 (hb1.trans hg)
          rw [Real.rpow_neg_one] at h2
          have hcb : c ≤ b := by
            have h3 : Real.exp (-M) ≤ b := by
              rw [Real.exp_neg]; exact inv_le_of_inv_le₀ hb0 h2
            exact (Real.exp_le_exp.2 (by linarith)).trans h3
          have hm := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hc).ne'
            ENNReal.ofReal_ne_top hv
          have he' : ENNReal.ofReal c * ENNReal.ofReal (A * u) = ENNReal.ofReal u := by
            rw [← ENNReal.ofReal_mul hc.le]
            congr 1
            dsimp [A]
            field_simp
          rw [he'] at hm
          exact hm.trans_le ((mul_le_mul_left (ENNReal.ofReal_le_ofReal hcb) _).trans hb2)
        exact hv.elim (key 0 h0) (key 1 h1))
    rw [he] at hcmp
    exact P08.maximum_comparison_contraction measureReal_nonneg ((hp hAu).trans hpT) hcmp
  have hresult := hpoly p hp (hpT.trans (by norm_num)) hstep t ht
  rw [← ENNReal.ofReal_toReal (measure_ne_top (law x r) _)]
  exact ENNReal.ofReal_le_ofReal hresult

end CriticalFK.P93
