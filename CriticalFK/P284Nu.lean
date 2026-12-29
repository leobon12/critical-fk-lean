import CriticalFK.P284BD
import MoT.S04C1B

/-! P284: what the chains need to know about the measure `ν` of their beads (`BD`), and its proof for `D_{(κ+2)/2}` from `Q3_lengths`:
σ-finite, seen beads, power tails of both lengths with the exponent `b = rate < 1`, rule for constants. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
open CriticalFK.S41

namespace CriticalFK.P284

variable {γ : ℝ}

theorem lint_tail {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    ∫⁻ x in Ioi 0, (Ioi (ENNReal.ofReal z)).indicator (fun _ => (1 : ℝ≥0∞)) (ENNReal.ofReal x) * ENNReal.ofReal (x ^ (-1 - b)) =
      ENNReal.ofReal (z ^ (-b) / b) := by
  have e : ∀ x ∈ Ioi (0 : ℝ), (Ioi (ENNReal.ofReal z)).indicator (fun _ => (1 : ℝ≥0∞)) (ENNReal.ofReal x) * ENNReal.ofReal (x ^ (-1 - b)) =
      (Ioi z).indicator (fun x => ENNReal.ofReal (x ^ (-1 - b))) x := fun x hx => by
    by_cases h : z < x
    · rw [indicator_of_mem (show ENNReal.ofReal x ∈ Ioi _ from (ENNReal.ofReal_lt_ofReal_iff (mem_Ioi.1 hx)).2 h),
        indicator_of_mem (mem_Ioi.2 h), one_mul]
    · rw [indicator_of_notMem (show ENNReal.ofReal x ∉ Ioi _ from fun h' => h ((ENNReal.ofReal_lt_ofReal_iff (mem_Ioi.1 hx)).1 h')),
        indicator_of_notMem (show x ∉ Ioi z from h), zero_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioi e, setLIntegral_indicator measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hz.le)]
  have h1 : -1 - b < -1 := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt h1 hz)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => Real.rpow_nonneg (hz.trans hx).le _), integral_Ioi_rpow_of_lt h1 hz]
  congr 1
  rw [show -1 - b + 1 = -b by ring, neg_div_neg_eq]

/-- **The data of a bead measure**, from the lengths of the shape. -/
theorem bd_of {W : ℝ} (hγ : Near γ) (hW : 0 < wedgeDrift γ W) (hb : rate γ W < 1)
    (h : ∀ s : Side, (∀ᵐ ω ∂noise, 0 < len γ s (beadShape γ W ω) ∧ len γ s (beadShape γ W ω) < ⊤) ∧
      ∫⁻ ω, len γ s (beadShape γ W ω) ^ rate γ W ∂noise < ⊤) : BD γ (rate γ W) (beadLaw γ W) := by
  have hp : 0 < γ := (Real.sqrt_nonneg 3).trans_lt hγ.1
  have hb0 : 0 < rate γ W := div_pos (mul_pos two_pos hW) hp
  have hgood : ∀ᵐ ω ∂noise, P285.Good γ (beadShape γ W ω) := by
    filter_upwards [(h .left).1, (h .right).1] with ω h1 h2 s
    cases s
    · exact h1
    · exact h2
  have hok : ∀ᵐ k ∂beadLaw γ W, Ok γ k := by
    refine ae_beadLaw W (fun k c H => H.shift c) (h .left).1 hp.ne' ?_
    have h1 : ∀ᵐ ω ∂noise, lenM γ (beadShape γ W ω) univ ≠ 0 := hgood.mono fun ω hω => by
      rw [P285.lenM_univ]; exact ((hω .left).1.trans_le le_self_add).ne'
    filter_upwards [hgood, ae_same hγ W h1] with ω a b using ⟨a, b⟩
  have htail : ∀ s, ∃ K : ℝ, 0 < K ∧ ∀ z : ℝ, 0 < z → beadLaw γ W {k | ENNReal.ofReal z < len γ s k} = ENNReal.ofReal (K * z ^ (-rate γ W)) := by
    intro s
    have m0 : mom γ W (len γ s) ≠ 0 := by
      intro h0
      have hm : AEMeasurable (fun ω => len γ s (beadShape γ W ω) ^ rate γ W) noise :=
        ((P285.measurable_len γ s).comp_aemeasurable (S04C3.aem_zero latH γ (by norm_num) (wedgeDrift γ W))).pow_const _
      have h2 : ∀ᵐ _ω ∂noise, False := by
        filter_upwards [(lintegral_eq_zero_iff' hm).1 h0, (h s).1] with ω h6 h7
        exact (ENNReal.rpow_pos h7.1 h7.2.ne).ne' h6
      exact absurd (measure_univ (μ := noise)) (by rw [ae_iff] at h2; simp at h2)
    have m1 : mom γ W (len γ s) ≠ ⊤ := (h s).2.ne
    have hM := ENNReal.toReal_pos m0 m1
    refine ⟨2 / γ * (mom γ W (len γ s)).toReal / rate γ W, by positivity, fun z hz => ?_⟩
    have mS : MeasurableSet {k : HField | ENNReal.ofReal z < len γ s k} := measurableSet_lt measurable_const (P285.measurable_len γ s)
    have h3 := lint_hom hp (hom_len γ s) (h s).1 (F := (Ioi (ENNReal.ofReal z)).indicator fun _ => (1 : ℝ≥0∞))
      (measurable_const.indicator measurableSet_Ioi)
    rw [lint_tail hb0 hz] at h3
    have h4 : ∫⁻ k, (Ioi (ENNReal.ofReal z)).indicator (fun _ => (1 : ℝ≥0∞)) (len γ s k) ∂beadLaw γ W =
        beadLaw γ W {k | ENNReal.ofReal z < len γ s k} := by
      rw [← lintegral_indicator_one mS]; rfl
    rw [← h4, h3, ← ENNReal.ofReal_toReal m1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal hM.le]
    congr 1; ring
  refine ⟨hp, hb0, hb, ?_, hok, htail, fun a => ?_⟩
  · obtain ⟨K, -, hK⟩ := htail .left
    let S : ℕ → Set HField := fun n => {k | ENNReal.ofReal (1 / ((n : ℝ) + 1)) < len γ .left k} ∪ {k | len γ .left k = 0}
    refine Measure.sigmaFinite_of_countable (S := range S) (countable_range S) ?_ ?_
    · rintro _ ⟨n, rfl⟩
      have h0 : beadLaw γ W {k | len γ .left k = 0} = 0 := by
        have : ∀ᵐ k ∂beadLaw γ W, ¬ len γ .left k = 0 := hok.mono fun k hk => (hk.1 .left).1.ne'
        exact measure_eq_zero_iff_ae_notMem.2 this
      refine (measure_union_le _ _).trans_lt ?_
      rw [h0, add_zero, hK _ (by positivity)]
      exact ENNReal.ofReal_lt_top
    · refine eq_univ_of_forall fun k => ?_
      by_cases h0 : len γ .left k = 0
      · exact ⟨S 0, ⟨0, rfl⟩, Or.inr h0⟩
      · by_cases ht : len γ .left k = ⊤
        · exact ⟨S 0, ⟨0, rfl⟩, Or.inl (by rw [mem_ofPred_eq, ht]; exact ENNReal.ofReal_lt_top)⟩
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos h0 ht)
          exact ⟨S n, ⟨n, rfl⟩, Or.inl ((ENNReal.ofReal_lt_iff_lt_toReal (by positivity) ht).2 hn)⟩
  · have h1 := (S04C1.symm_bead γ (wedgeDrift γ W)).2.2 a
    have h2 : beadMeasure γ (wedgeDrift γ W) = ENNReal.ofReal (wedgeDrift γ W) • beadLaw γ W := diskField_eq hW.le
    have m2 : Measurable fun h : HField => IGBlueprint.shift h a := S04C3.meas_shift measurable_id measurable_const
    rw [h2, Measure.map_smul _ m2.aemeasurable, smul_comm] at h1
    have h3 := ENNReal.ofReal_pos.2 hW
    have h4 := congrArg (fun m => (ENNReal.ofReal (wedgeDrift γ W))⁻¹ • m) h1
    simp only [smul_smul, ENNReal.inv_mul_cancel h3.ne' ENNReal.ofReal_ne_top, one_smul] at h4
    rw [← mul_assoc, ENNReal.inv_mul_cancel h3.ne' ENNReal.ofReal_ne_top, one_mul] at h4
    rw [h4]
    congr 3
    unfold rate; field_simp

theorem near_sq {γ : ℝ} (h : Near γ) : 3 < γ ^ 2 ∧ γ ^ 2 ≤ 4 := by
  have h0 := Real.sqrt_nonneg 3
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  exact ⟨by nlinarith [h.1], by nlinarith [h.1, h.2]⟩

theorem near_pos {γ : ℝ} (h : Near γ) : 0 < γ := (Real.sqrt_nonneg 3).trans_lt h.1

theorem rate_mem {γ : ℝ} (h : Near γ) : 0 < rate γ (beadWeight γ) ∧ rate γ (beadWeight γ) < 1 := by
  obtain ⟨h1, h2⟩ := near_sq h
  rw [rate_bead (near_pos h).ne']
  exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩

theorem bead_bd (h : Q3_lengths) (hγ : Near γ) : BD γ (rate γ (beadWeight γ)) (beadLaw γ (beadWeight γ)) := by
  have H := h beadWeight (Or.inr rfl) γ hγ
  refine bd_of hγ ?_ (rate_mem hγ).2 fun s => ⟨(H s).1, (H s).2.2.1⟩
  unfold wedgeDrift beadWeight
  exact div_pos (by linarith) (near_pos hγ)

end CriticalFK.P284
