import CriticalFK.P08Markov
import CriticalFK.P08Probability

/-! The parameter-uniform disk bootstrap. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set IGBlueprint MoT MoT.Anc
open scoped ENNReal

namespace CriticalFK.P08

/-- The sole external input: tightness on a compact disk, with exactly
the near-critical normalization of (2.1). -/
def ParentAreaTightness : Prop :=
  ∃ γ₀ : ℝ, γ₀ ∈ Ioo 0 2 ∧
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 1 ≤ M ∧
      ∀ γ ∈ Ioo γ₀ 2,
        (gffLaw (ballW 0 1) (fun _ => 0))
          {h | ENNReal.ofReal M <
            qArea γ h (Metric.closedBall 0 (3 / 4 : ℝ)) /
              ENNReal.ofReal (2 * (2 - γ))} ≤ ENNReal.ofReal ε

theorem disk_tails (hT : ParentAreaTightness) :
    ∃ a γ₀ C t₀ : ℝ, 0 < a ∧ γ₀ ∈ Ioo 0 2 ∧ 0 ≤ C ∧ 1 ≤ t₀ ∧
      ∀ γ ∈ Ioo γ₀ 2, ∀ t : ℝ, t₀ ≤ t →
        diskLaw {h | ENNReal.ofReal t < F12.normalizedDiskMass γ h} ≤
          ENNReal.ofReal (C * t ^ (-a)) := by
  letI := F12.diskLaw_probability
  obtain ⟨Y, R, E, hYm, hRm, hEm, hYlaw, hi, hiR, hEf, hlow⟩ := two_disk_decomposition
  obtain ⟨M, hM0, hgood⟩ := exists_good_level (hEm.comp hRm) hEf
  let c := Real.exp (4 * Real.log (1 / 8) - 2 * M)
  have hc : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := by
    apply Real.exp_lt_one_iff.2
    have hlog : Real.log (1 / 8 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  let A := c⁻¹
  have hA : 1 < A := (one_lt_inv₀ hc).2 hc1
  have hA0 : 0 < A := zero_lt_one.trans hA
  obtain ⟨γ₀, hγ₀, hT⟩ := hT
  obtain ⟨T, hT1, hT⟩ := hT (1 / 2) (by norm_num)
  have hsmall : ∀ γ ∈ Ioo γ₀ 2,
      diskLaw {h | ENNReal.ofReal T < F12.normalizedDiskMass γ h} ≤
        ENNReal.ofReal (1 / 2 : ℝ) := by
    intro γ hγ
    refine le_trans (b := diskLaw {h | ENNReal.ofReal T <
      qArea γ h (Metric.closedBall 0 (3 / 4 : ℝ)) /
        ENNReal.ofReal (2 * (2 - γ))}) ?_ (hT γ hγ)
    apply measure_mono
    intro h hh
    change ENNReal.ofReal T < F12.normalizedDiskMass γ h at hh
    change ENNReal.ofReal T < qArea γ h (Metric.closedBall 0 (3 / 4 : ℝ)) /
      ENNReal.ofReal (2 * (2 - γ))
    apply lt_of_lt_of_le hh
    exact ENNReal.div_le_div_right (measure_mono
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))) _
  obtain ⟨a, C, ha, hC, hpoly⟩ := polynomial_of_contraction hA hT1
  refine ⟨a, γ₀, C, T, ha, hγ₀, hC, hT1, fun γ hγ t ht => ?_⟩
  let p : ℝ → ℝ := fun t =>
    diskLaw.real {h | ENNReal.ofReal t < F12.normalizedDiskMass γ h}
  have hp : Antitone p := fun u v huv => measureReal_mono fun h hh =>
    (ENNReal.ofReal_le_ofReal huv).trans_lt hh
  have hpT : p T ≤ 1 / 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsmall γ hγ)
    simpa only [p, Measure.real,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using h
  have hstep : ∀ u, T ≤ u → p (A * u) ≤ (8 / 9 : ℝ) * p u := by
    intro u hu
    have hu0 : 0 < u := (by norm_num : (0 : ℝ) < 1).trans_le (hT1.trans hu)
    have hAu : T ≤ A * u := hu.trans (le_mul_of_one_le_left hu0.le hA.le)
    have hS : MeasurableSet {h | ENNReal.ofReal (A * u) < F12.normalizedDiskMass γ h} :=
      measurableSet_lt measurable_const (disk_mass_measurable γ)
    have he : diskLaw.real (Y 0 ⁻¹'
        {h | ENNReal.ofReal (A * u) < F12.normalizedDiskMass γ h}) = p (A * u) := by
      change (diskLaw _).toReal = _
      rw [← Measure.map_apply (hYm 0) hS, hYlaw 0]
      rfl
    have hcmp := independent_good_event_comparison (hYm 0) (hYm 1) hi
      ((hYlaw 1).trans (hYlaw 0).symm) hiR hS
      (measurableSet_le hEm measurable_const) hgood
      (A := {h | ENNReal.ofReal u < F12.normalizedDiskMass γ h})
      (show ∀ᵐ h ∂diskLaw,
        (F12.normalizedDiskMass γ (Y 0 h) > ENNReal.ofReal (A * u) ∨
          F12.normalizedDiskMass γ (Y 1 h) > ENNReal.ofReal (A * u)) →
        E (R h) ≤ ENNReal.ofReal (Real.exp M) →
        ENNReal.ofReal u < F12.normalizedDiskMass γ h from by
        filter_upwards [hlow γ ⟨hγ₀.1.trans hγ.1, hγ.2⟩] with h hh
        intro hv hg
        have hi' : ∀ i, ENNReal.ofReal (A * u) < F12.normalizedDiskMass γ (Y i h) →
            ENNReal.ofReal u < F12.normalizedDiskMass γ h := by
          intro i hv
          have hm := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hc).ne'
            ENNReal.ofReal_ne_top hv
          have he' : ENNReal.ofReal c * ENNReal.ofReal (A * u) = ENNReal.ofReal u := by
            rw [← ENNReal.ofReal_mul hc.le]
            congr 1
            dsimp [A]
            field_simp
          rw [he'] at hm
          exact hm.trans_le (hh M hM0 hg i)
        exact hv.elim (hi' 0) (hi' 1))
    rw [he] at hcmp
    exact maximum_comparison_contraction measureReal_nonneg ((hp hAu).trans hpT) hcmp
  have hresult := hpoly p hp (hpT.trans (by norm_num)) hstep t ht
  rw [← ENNReal.ofReal_toReal (measure_ne_top diskLaw _)]
  exact ENNReal.ofReal_le_ofReal hresult

end CriticalFK.P08
