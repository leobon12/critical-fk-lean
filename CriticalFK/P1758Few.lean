import CriticalFK.P1758Count
import CriticalFK.P191Window
import CriticalFK.P663Measurable

/-! P1758: only finitely many loops of the critical sphere are longer than ε (fact E). The mean number of these loops is the
tail of the explicit law of length and area in the cut identity. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1758
open CriticalFK.S08 CriticalFK.S09 CriticalFK.P701
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)

theorem tail_finite {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) : palmParameterLaw 1 C {p | a ≤ p.1} < ⊤ := by
  have hm : MeasurableSet {p : ℝ × ℝ | a ≤ p.1} := measurableSet_le measurable_const measurable_fst
  let K := ENNReal.ofReal (C * a ^ (-5 : ℤ)) * ENNReal.ofReal (a ^ (-2 : ℤ))
  let f : ℝ → ℝ≥0∞ := (Ici a).indicator fun s => K * ENNReal.ofReal (s ^ (-2 : ℝ))
  have hf : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Ici
  have hu : Measurable ((Icc (0:ℝ) 1).indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator measurableSet_Icc
  have hi : ∫⁻ s, f s < ⊤ := by
    rw [lintegral_indicator measurableSet_Ici, lintegral_const_mul _ (by fun_prop), ← restrict_Ioi_eq_restrict_Ici]
    refine ENNReal.mul_lt_top (by finiteness) ?_
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha).lintegral_lt_top
  rw [palmParameterLaw, withDensity_apply _ hm]
  calc _ ≤ ∫⁻ p in {p : ℝ × ℝ | a ≤ p.1}, f p.1 * (Icc (0:ℝ) 1).indicator 1 p.2 := by
        refine setLIntegral_mono' hm fun p hp => ?_
        have hp : a ≤ p.1 := hp
        have h0 := ha.trans_le hp
        by_cases hv : 0 < p.2 ∧ p.2 < 1
        · rw [indicator_of_mem (show p.2 ∈ Icc (0 : ℝ) 1 from ⟨hv.1.le, hv.2.le⟩), Pi.one_apply, mul_one]
          change _ ≤ (Ici a).indicator (fun s => K * ENNReal.ofReal (s ^ (-2 : ℝ))) p.1
          rw [indicator_of_mem (show p.1 ∈ Ici a from hp)]
          refine (P191.palmDensity_le h0 hC le_rfl).trans ?_
          have e : p.1 ^ (-2 : ℝ) = p.1 ^ (-2 : ℤ) := by rw [← Real.rpow_intCast]; norm_num
          rw [e]
          have e1 : p.1 ^ (-5 : ℤ) ≤ a ^ (-5 : ℤ) := by
            rw [zpow_neg, zpow_neg]; norm_cast; gcongr
          have e2 : p.1 ^ (-2 : ℤ) ≤ a ^ (-2 : ℤ) := by
            rw [zpow_neg, zpow_neg]; norm_cast; gcongr
          refine mul_le_mul' ?_ le_rfl
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e1 hC)) (ENNReal.ofReal_le_ofReal e2)
        · rw [palmDensity, ite_eq_right fun h => hv h.2]; exact zero_le
    _ ≤ ∫⁻ p : ℝ × ℝ, f p.1 * (Icc (0:ℝ) 1).indicator 1 p.2 := setLIntegral_le_lintegral _ _
    _ = (∫⁻ s, f s) * ∫⁻ v, (Icc (0:ℝ) 1).indicator 1 v := by
        rw [Measure.volume_eq_prod]; exact lintegral_prod_mul hf.aemeasurable hu.aemeasurable
    _ < ⊤ := by
        refine ENNReal.mul_lt_top hi ?_
        rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]; finiteness

theorem long_finite (h9 : S08.P5_9) {a : ℝ} (ha : 0 < a) : sphereMarkedLaw {y | a ≤ intrinsicLength y.1.1.1 y.2.1} < ⊤ := by
  have h4 := P192.intrinsic_version_closed
  have q1 := (P189.pair_facts_of h4 (P191.kernel_exists P663.U5_9_measurable_of)).1
  have hU : {y : SphereMarked | a ≤ intrinsicLength y.1.1.1 y.2.1} =
      ⋃ n : ℕ, {y | a ≤ intrinsicLength y.1.1.1 y.2.1 ∧ intrinsicLength y.1.1.1 y.2.1 ≤ n} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => (exists_nat_ge _).imp fun _ h' => ⟨h,h'⟩, fun ⟨_,h⟩ => h.1⟩
  have hmono : Monotone fun n : ℕ => {y : SphereMarked | a ≤ intrinsicLength y.1.1.1 y.2.1 ∧ intrinsicLength y.1.1.1 y.2.1 ≤ n} :=
    fun n m h y hy => ⟨hy.1, hy.2.trans (by exact_mod_cast h)⟩
  rw [hU, hmono.measure_iUnion]
  refine (iSup_le fun n => ?_).trans_lt (tail_finite (C := criticalPalmConstant) ha (by unfold criticalPalmConstant; positivity))
  have hm : MeasurableSet {p : ℝ × ℝ | a ≤ p.1} := measurableSet_le measurable_const measurable_fst
  rw [← q1, Measure.map_apply measurable_fst hm]
  exact (P191.window_mass h9.1 h4 a n).le.trans (measure_mono fun p hp => hp.1)

/-- **(E)** -/
theorem fewLong_of (h9 : S08.P5_9) : FewLong := by
  intro ℓ hℓ
  have hL := P189.length_core h9.1 P192.intrinsic_version_closed
  obtain ⟨⟨L, hLm, h1, h2⟩, -, -, -⟩ := hL
  have hp : IsProbabilityMeasure sphereSamplingLaw := by
    have : IsProbabilityMeasure (S09.sphereSamplingLaw.map Prod.fst) := by rw [sampling_fst]; infer_instance
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 this
  have h3 := P1602.ae_fst_of (ρ := S09.sphereSamplingLaw)
    (p := fun T => ∀ i : Occurrence T.2, S09.intrinsicLength T.1 (occurrenceLoop i) = L (T.1,occurrenceLoop i)) h1
  rw [sampling_fst] at h3
  have key : ∀ n : ℕ, ∀ᵐ T ∂sphereLoops, {i : Occurrence T.2 | 1 / ((n:ℝ) + 1) ≤ L (T.1,occurrenceLoop i)}.Finite := fun n => by
    have ha : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    set a := 1 / ((n:ℝ) + 1)
    let W : Set (ST2.State × Loop) := {q | a ≤ L q}
    have hW : MeasurableSet W := measurableSet_le measurable_const hLm
    have f1 : sphereMarkedLaw {y | (y.1.1.1,y.2.1) ∈ W} < ⊤ := by
      refine lt_of_le_of_lt (le_of_eq ?_) (long_finite h9 ha)
      refine measure_congr (h2.mono fun y hy => propext ?_)
      change a ≤ L (y.1.1.1,y.2.1) ↔ a ≤ intrinsicLength y.1.1.1 y.2.1
      rw [show intrinsicLength y.1.1.1 y.2.1 = L (y.1.1.1,y.2.1) from hy]
    have f2 : decoratedLoopPalm (ST2.Pcrit : Measure ST2.State) (ST3.cle4Law : Measure LoopCollection) (P189.forget ⁻¹' W) < ⊤ := by
      rw [← P191.marked_forget hW]; exact f1
    have hW' := P189.measurable_forget hW
    rw [← lintegral_indicator_one hW', P170.decorated_lintegral _ _ (measurable_one.indicator hW')] at f2
    have hG : Measurable fun q : (ST2.State × LoopCollection) × Loop => W.indicator (1 : ST2.State × Loop → ℝ≥0∞) (q.1.1,q.2) :=
      (measurable_one.indicator hW).comp (by fun_prop)
    have hS : Measurable fun T : ST2.State × LoopCollection => ∫⁻ l, W.indicator (1 : ST2.State × Loop → ℝ≥0∞) (T.1,l) ∂loopCounting T.2 :=
      Measurable.lintegral_kernel_prod_right' (κ := P170.countingKernel.comap (Prod.snd : ST2.State × LoopCollection → _) measurable_snd) hG
    have f3 : ∫⁻ T, ∫⁻ l, W.indicator (1 : ST2.State × Loop → ℝ≥0∞) (T.1,l) ∂loopCounting T.2 ∂sphereLoops < ⊤ := by
      refine lt_of_le_of_lt (le_of_eq ?_) f2
      refine (lintegral_prod _ hS.aemeasurable).trans ?_
      refine lintegral_congr fun s => lintegral_congr fun Γ => lintegral_congr fun l => ?_
      have : ∀ b : Bool, (P189.forget ⁻¹' W).indicator (1 : DecoratedPalmPoint → ℝ≥0∞) ((s,Γ,l,b) : DecoratedPalmPoint) = W.indicator 1 (s,l) := fun b => rfl
      simp only [this, lintegral_const, measure_univ, mul_one]
    filter_upwards [ae_lt_top hS f3.ne] with T hT
    rw [counting_int (ψ := fun l => W.indicator (1 : ST2.State × Loop → ℝ≥0∞) (T.1,l)) ((measurable_one.indicator hW).comp (by fun_prop))] at hT
    refine (ENNReal.finite_const_le_of_tsum_ne_top hT.ne one_ne_zero).subset fun i hi => ?_
    change (1:ℝ≥0∞) ≤ W.indicator (1 : ST2.State × Loop → ℝ≥0∞) (T.1,occurrenceLoop i)
    rw [indicator_of_mem (show (T.1,occurrenceLoop i) ∈ W from hi)]; exact le_rfl
  filter_upwards [ae_all_iff.2 key, h3, hℓ.eq] with T k1 k2 k3 ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine (k1 n).subset fun i hi => ?_
  have hi : ε < ℓ (T.1,occurrenceLoop i) := hi
  change _ ≤ L _
  rw [← k2 i, ← k3 i]
  exact hn.le.trans hi.le

end CriticalFK.P1758
