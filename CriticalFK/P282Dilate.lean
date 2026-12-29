import CriticalFK.P282Rule
import CriticalFK.P282Median

/-! P282: the rule for all dilations at once, `Dil γ h`, for almost every bead, also at `γ = 2`: there the critical length is
the vague limit along one sequence of parameters, and each term obeys the rule up to a factor which tends to 1. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P282
open CriticalFK.S41 CriticalFK.S04

variable {γ η a : ℝ} {h : HField}

theorem edgeLen_mv (H : EdgeRule η hWin {0}ᶜ h) (ha : 0 < a) (b : ℝ) :
    edgeLen η {0}ᶜ (S15A51.mv η a b h) = ENNReal.ofReal (Real.exp (η / 2 * b)) • (edgeLen η {0}ᶜ h).map fun x => a⁻¹ * x := by
  have e : ∀ g : HField, edgeLen η {0}ᶜ g = qLen η g := fun g => edgeLen_half _ _ _
  rw [e, e]
  ext A hA
  rw [S15A51.len_move H ha, Measure.smul_apply, Measure.map_apply (measurable_const_mul _) hA, S13R1.pre_mul ha.ne', smul_eq_mul]

/-- The approximation of the length in a dilated chart; the chart may use another parameter. -/
theorem below_dil (γ : ℝ) (H : EdgeRule η hWin {0}ᶜ h) (ha : 0 < a) :
    boundaryBelow η {0}ᶜ (chg γ hWin (mulChart (a : ℂ)) h) =
      ENNReal.ofReal (Real.exp (η / 2 * ((Q γ - Q η) * Real.log a))) • (boundaryBelow η {0}ᶜ h).map fun x => a⁻¹ * x := by
  unfold boundaryBelow
  rw [chg_change γ η ha, edgeLen_mv H ha, Measure.map_smul _ (measurable_const_mul _).aemeasurable, smul_comm]

theorem dil_below (hγ : γ < 2) (H : EdgeRule γ hWin {0}ᶜ h) : Dil γ h := by
  intro a ha
  have e : ∀ g : HField, lenM γ g = ENNReal.ofReal (boundaryScale γ) • boundaryBelow γ {0}ᶜ g := fun g => by
    unfold lenM halfLength boundaryInitial; rw [ite_eq_right hγ.ne]
  rw [e, e, below_dil γ H ha, Measure.map_smul _ (measurable_const_mul _).aemeasurable]
  simp

theorem continuousAt_Q : ContinuousAt Q 2 := by
  have e : Q = fun g : ℝ => 2 / g + g / 2 := by funext g; rfl
  rw [e]
  exact (continuousAt_const.div continuousAt_id two_ne_zero).add (continuousAt_id.div_const 2)

theorem limit_dil (H : ∀ n, EdgeRule (P99.par n) hWin {0}ᶜ h) (ha : 0 < a) {μ : Measure ℝ}
    (hμ : BoundarySequenceLimit {0}ᶜ P99.par h μ) :
    BoundarySequenceLimit {0}ᶜ P99.par (chg 2 hWin (mulChart (a : ℂ)) h) (μ.map fun x => a⁻¹ * x) := by
  obtain ⟨h1, h2, h3⟩ := hμ
  have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha.ne'
  have mm : Measurable fun x : ℝ => a⁻¹ * x := measurable_const_mul _
  have cm : Continuous fun x : ℝ => a⁻¹ * x := continuous_const.mul continuous_id
  refine ⟨?_, fun K hK hKI => ?_, fun f hf hc hs => ?_⟩
  · rw [compl_compl] at h1 ⊢
    rw [Measure.map_apply mm (measurableSet_singleton 0)]
    refine measure_mono_null (fun x hx => ?_) h1
    exact (mul_eq_zero.1 (show a⁻¹ * x = 0 from hx)).resolve_left ha'
  · rw [Measure.map_apply mm hK.measurableSet]
    refine h2 _ ((Homeomorph.mulLeft₀ a⁻¹ ha').isCompact_preimage.2 hK) fun x hx h0 => hKI hx ?_
    rw [mem_singleton_iff.1 h0]; simp
  · have hf' : Continuous fun x => f (a⁻¹ * x) := hf.comp cm
    have hc' : HasCompactSupport fun x => f (a⁻¹ * x) := hc.comp_homeomorph (Homeomorph.mulLeft₀ a⁻¹ ha')
    have hs' : tsupport (fun x => f (a⁻¹ * x)) ⊆ {0}ᶜ := fun x hx h0 => by
      have : a⁻¹ * x ∈ tsupport f := tsupport_comp_subset_preimage f cm hx
      exact hs this (by rw [mem_singleton_iff.1 h0]; simp)
    have e : ∀ n, ∫ x, f x ∂boundaryBelow (P99.par n) {0}ᶜ (chg 2 hWin (mulChart (a : ℂ)) h) =
        Real.exp (P99.par n / 2 * ((Q 2 - Q (P99.par n)) * Real.log a)) *
          ∫ x, f (a⁻¹ * x) ∂boundaryBelow (P99.par n) {0}ᶜ h := fun n => by
      rw [below_dil 2 (H n) ha, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul,
        integral_map mm.aemeasurable hf.aestronglyMeasurable]
    simp only [e]
    rw [integral_map mm.aemeasurable hf.aestronglyMeasurable]
    have t1 : Tendsto (fun n => Real.exp (P99.par n / 2 * ((Q 2 - Q (P99.par n)) * Real.log a))) atTop (𝓝 1) := by
      have t2 := (P99.tendsto_par.div_const 2).mul
        (((continuousAt_Q.tendsto.comp P99.tendsto_par).const_sub (Q 2)).mul_const (Real.log a))
      have t3 := (Real.continuous_exp.tendsto _).comp t2
      simpa [Function.comp_def] using t3
    simpa using t1.mul (h3 _ hf' hc' hs')

theorem dil_two (H : ∀ n, EdgeRule (P99.par n) hWin {0}ᶜ h) (hM : Mass 2 h) : Dil 2 h := by
  intro a ha
  have e : ∀ g : HField, lenM 2 g = ENNReal.ofReal (boundaryScale 2) • boundaryCritical hWin {0}ᶜ g := fun g => by
    unfold lenM halfLength boundaryInitial; rw [ite_eq_left rfl]
  have hex : ∃ μ, BoundarySequenceLimit {0}ᶜ P99.par h μ := by
    by_contra hn
    have h0 : boundaryCritical hWin {0}ᶜ h = 0 := dite_eq_right hn
    have := hM.1
    rw [e, h0] at this
    simp at this
  obtain ⟨μ, hμ⟩ := hex
  rw [e, e, P99.critical_eq hμ, P99.critical_eq (limit_dil H ha hμ), Measure.map_smul _ (measurable_const_mul _).aemeasurable]

theorem ae_dil (W : ℝ) (hγ : γ ∈ Ioc (0 : ℝ) 2) (hM : ∀ᵐ h ∂beadLaw γ W, Mass γ h) : ∀ᵐ h ∂beadLaw γ W, Dil γ h := by
  rcases hγ.2.lt_or_eq with hlt | rfl
  · exact (ae_rule γ W ⟨hγ.1, hlt⟩).mono fun h H => dil_below hlt H
  · have h0 : ∀ n, 0 < P99.par n := fun n => by
      show 0 < 2 - 1 / (((boundarySubsequence n : ℕ) : ℝ) + 2)
      have h1 : (0 : ℝ) ≤ (boundarySubsequence n : ℕ) := Nat.cast_nonneg _
      have h2 : 1 / (((boundarySubsequence n : ℕ) : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
      linarith
    filter_upwards [ae_all_iff.2 fun n => ae_rule 2 W ⟨h0 n, P99.par_lt n⟩, hM] with h H hm
    exact dil_two H hm

end CriticalFK.P282
