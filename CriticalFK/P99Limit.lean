import CriticalFK.P99Beads
import CriticalFK.P91Split

/-! P99, L4.4 limiting-law packet. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal Classical

namespace CriticalFK.P99
open CriticalFK.S04

/-- The critical area lives on the strip. -/
theorem chaos_off {U : Window} (h : Fld U) : S01.criticalChaos h (points U)ᶜ = 0 := by
  unfold S01.criticalChaos
  split_ifs with H
  · exact H.choose_spec.1.1
  · simp

theorem cayley_lt {w : ℂ} (h : 0 < w.im) : ‖S04.cayley w‖ < 1 := by
  have key : ‖w - Complex.I‖ < ‖w + Complex.I‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    nlinarith
  show ‖(w - Complex.I) / (w + Complex.I)‖ < 1
  rw [norm_div, div_lt_one ((norm_nonneg _).trans_lt key)]
  exact key

theorem compactify_mem {z : ℂ} (hz : z ∈ points quantumStrip) : ‖compactify z‖ < 1 :=
  cayley_lt (S06O2.conf_exp.maps hz)

/-- The area on the closed disk is carried by the open disk. -/
theorem area_off (h : StripField) : (S04.stripArea 2 h).map compactify {z | ‖z‖ < 1}ᶜ = 0 := by
  have hm : MeasurableSet {z : ℂ | ‖z‖ < 1}ᶜ := (isOpen_lt continuous_norm continuous_const).measurableSet.compl
  rw [Measure.map_apply measurable_compactify hm, S04.stripArea, ite_eq_left rfl]
  exact measure_mono_null (fun z hz hzs => hz (compactify_mem hzs)) (chaos_off h)

/-- What is said of the area of the critical disk. -/
def AreaGood (μ : FiniteMeasure ℂ) : Prop :=
  0 < (μ : Measure ℂ) univ ∧ (μ : Measure ℂ) {z | ‖z‖ < 1}ᶜ = 0 ∧ ∫⁻ z, (μ : Measure ℂ) {z} ∂P91.lenKer μ = 0

theorem measurableSet_areaGood : MeasurableSet {μ : FiniteMeasure ℂ | AreaGood μ} := by
  have hm : ∀ B : Set ℂ, MeasurableSet B → Measurable fun ν : FiniteMeasure ℂ => (ν : Measure ℂ) B := fun B hB =>
    (Measure.measurable_coe hB).comp measurable_subtype_coe
  refine (measurableSet_lt measurable_const (hm _ MeasurableSet.univ)).inter
    ((hm _ (isOpen_lt continuous_norm continuous_const).measurableSet.compl (measurableSet_singleton 0)).inter ?_)
  exact (Measurable.lintegral_kernel_prod_right' (κ := P91.lenKer) P91.measurable_atom) (measurableSet_singleton 0)

theorem areaGood_shift {h : StripField} (c : ℝ) (h0 : 0 < S04.stripArea 2 h univ) (h1 : S04.stripArea 2 h univ < ⊤)
    (h2 : ∀ z, (S04.stripArea 2 h).map compactify {z} = 0) : AreaGood (areaOf 2 (shift h c)) := by
  have he : 0 < ENNReal.ofReal (Real.exp (2 * c)) := ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have hf : S04.stripArea 2 (shift h c) univ < ⊤ := by
    rw [stripArea_shift, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1
  refine ⟨?_, ?_, (P91.noAtom_iff _).1 fun z => ?_⟩
  · rw [coe_areaOf hf, Measure.map_apply measurable_compactify MeasurableSet.univ, preimage_univ, stripArea_shift, Measure.smul_apply,
      smul_eq_mul]
    exact ENNReal.mul_pos he.ne' h0.ne'
  · rw [coe_areaOf hf]; exact area_off _
  · rw [coe_areaOf hf, stripArea_shift, Measure.map_smul _ measurable_compactify.aemeasurable, Measure.smul_apply, h2 z, smul_zero]

/-- **L4.4, limiting law.** -/
theorem L4_4_limit_of (hc : CriticalFK.S04.U4_2_local_chaos) (h2 : CriticalFK.S04.U4_2_untilted_limit)
    (h3 : CriticalFK.S04.U4_2_vanishing_tilt) : CriticalFK.S04.L4_4_limit := by
  intro s hs
  have hj := L4_4_joint_of h2 h3
  have H := P91.critical_good hc hj hs
  have hD := ((hj s hs).1 2 (Or.inr rfl)).1
  have hb := scale_pos h2 h3 (Or.inr rfl)
  have hA : ∀ᵐ d ∂diskLaw 2 s, AreaGood d.2.1 := by
    rw [diskLaw, shapeLaw, ite_eq_left rfl]
    refine (ae_map_iff hD.aemeasurable (measurable_snd.fst measurableSet_areaGood)).2 ?_
    filter_upwards [(h2.2.1 2 (Or.inr rfl)).2.2, h2.2.2.2.2.2.2.2] with ω h5 h6
    rw [diskState_eq hb]
    exact areaGood_shift _ h5.1 h5.2.1 fun z => (h6.2.2.2 z).1
  refine ⟨marking hc h2 h3 hs, ?_, ((U4_2_unit_limit_of h2 h3).2.2.2.2 s hs).1, P91.split_eq hs H, fun t _ =>
    ⟨P91.prescribed_fst t, P91.auxiliary_fst hs H t⟩⟩
  filter_upwards [H, hA] with d h5 h6
  have h7 := (P91.noAtom_iff d.2.1).2 h6.2.2
  have pair : ∀ μ : Measure ℂ, (∀ z, μ {z} = 0) → μ {-1, 1} = 0 := fun μ h => by
    rw [insert_eq]; exact measure_union_null (h _) (h _)
  have o1 : (Metric.closedBall (0 : ℂ) 1)ᶜ ⊆ {z : ℂ | ‖z‖ < 1}ᶜ :=
    compl_subset_compl.2 fun z hz => mem_closedBall_zero_iff.2 (le_of_lt hz)
  have o2 : boundaryCircle ⊆ {z : ℂ | ‖z‖ < 1}ᶜ := fun z hz hz' => absurd hz (ne_of_lt hz')
  exact ⟨h5, h6.1, measure_mono_null o1 h6.2.1, measure_mono_null o2 h6.2.1, h7, pair _ h7, pair _ h5.2.2.1⟩

end CriticalFK.P99
