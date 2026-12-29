import CriticalFK.F04StrongMarkov
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! The germ zero-one law for a càdlàg real Lévy process. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.LevyRegularity
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

theorem germ_marg_eq (hB : MoT.Lev.IsLevy B P) (hBm : ∀ t, Measurable (B t)) {E : Set Ω} (hEm : MeasurableSet E)
    (hE : ∀ t : ℝ≥0, 0 < t → MeasurableSet[MoT.Lev.augFilt B P t] E) (I : Finset ℝ≥0) :
    (P.restrict E).map (fun ω (i : I) => B i ω) =
      (P E) • P.map (fun ω (i : I) => B i ω) := by
  have hm : Measurable (fun ω (i : I) => B i ω) := Measurable.of_eval fun i => hBm i
  have hf1 : IsFiniteMeasure ((P.restrict E).map (fun ω (i : I) => B i ω)) := inferInstance
  have hf2 : IsFiniteMeasure ((P E) • P.map (fun ω (i : I) => B i ω)) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hfm : StronglyMeasurable f := f.continuous.stronglyMeasurable
  rw [integral_map hm.aemeasurable hfm.aestronglyMeasurable, integral_smul_measure,
    integral_map hm.aemeasurable hfm.aestronglyMeasurable]
  let e : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1)⁻¹
  have he0 : ∀ n, 0 < e n := fun n => by positivity
  have hel : Tendsto e atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    rw [← NNReal.tendsto_coe]
    simpa [e] using this
  let Y : ℕ → Ω → (I → ℝ) := fun n ω i => B (e n + i) ω - B (e n) ω
  have hYm : ∀ n, Measurable (Y n) := fun n =>
    Measurable.of_eval fun i => (hBm _).sub (hBm _)
  have hYl : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 fun i : I => B i ω) := by
    filter_upwards [hB.cadlag, hB.zero] with ω hc h0
    rw [tendsto_pi_nhds]
    intro i
    have he : Tendsto e atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hel, .of_forall he0⟩
    have hei : Tendsto (fun n => e n + i) atTop (𝓝[>] (i : ℝ≥0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hel.add_const (i : ℝ≥0), ?_⟩
      exact .of_forall fun n => lt_add_of_pos_left _ (he0 n)
    have h1 := (hc.isRightContinuous i).tendsto.comp hei
    have h2 := (hc.isRightContinuous 0).tendsto.comp he
    simpa only [MoT.Lev.path, Function.comp_def, Y, h0, sub_zero] using h1.sub h2
  have hlim : ∀ Q : Measure Ω, IsFiniteMeasure Q → Q ≪ P →
      Tendsto (fun n => ∫ ω, f (Y n ω) ∂Q) atTop (𝓝 (∫ ω, f (fun i : I => B i ω) ∂Q)) := by
    intro Q hQ hQP
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ fun ω => f.norm_coe_le_norm _) ?_
    · exact (hfm.comp_measurable (hYm n)).aestronglyMeasurable
    · filter_upwards [hQP.ae_le hYl] with ω h
      exact (f.continuous.tendsto _).comp h
  have hind : ∀ n, ∫ ω, f (Y n ω) ∂(P.restrict E) = (P E).toReal * ∫ ω, f (Y n ω) ∂P := by
    intro n
    have h := (F04.Markov.natural_increment_filtration hB hBm).indep (e n)
    have hYs : Measurable[MeasurableSpace.comap
        ((fun ω u => B (e n + u) ω - B (e n) ω)) MeasurableSpace.pi] (Y n) := by
      have h1 : Measurable (fun (p : ℝ≥0 → ℝ) (i : I) => p i) :=
        Measurable.of_eval fun i => measurable_pi_apply _
      exact h1.comp (comap_measurable _)
    have hi : IndepFun (E.indicator fun _ => (1 : ℝ)) (fun ω => f (Y n ω)) P := by
      rw [IndepFun_iff_Indep]
      refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h ?_) ?_
      · exact measurable_iff_comap_le.1 (f.continuous.measurable.comp hYs)
      · exact measurable_iff_comap_le.1 (measurable_const.indicator (hE _ (he0 n)))
    have h2 := hi.integral_fun_mul_eq_mul_integral
      ((measurable_const.indicator hEm).aestronglyMeasurable)
      (hfm.comp_measurable (hYm n)).aestronglyMeasurable
    rw [integral_indicator_const _ hEm, smul_eq_mul, mul_one] at h2
    rw [← measureReal_def, ← h2, ← integral_indicator hEm]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ E <;> simp [hω]
  have hA := hlim (P.restrict E) inferInstance Measure.absolutelyContinuous_restrict
  simp_rw [hind] at hA
  exact tendsto_nhds_unique hA ((hlim P inferInstance Measure.AbsolutelyContinuous.rfl).const_mul _)


/-- Events observed arbitrarily close to zero have probability zero or one. -/
theorem germ_zero_one (hB : MoT.Lev.IsLevy B P) (hBm : ∀ t, Measurable (B t))
    {E : Set Ω}
    (hE : ∀ t : ℝ≥0, 0 < t → MeasurableSet[MoT.Lev.augFilt B P t] E) :
    P E = 0 ∨ P E = 1 := by
  have hEm : MeasurableSet E := (hE 1 one_pos).1
  have hp : Measurable (MoT.Lev.path B) := Measurable.of_eval hBm
  have hf2 : IsFiniteMeasure ((P E) • P.map (MoT.Lev.path B)) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  have hr : ∀ I : Finset ℝ≥0, Measurable (I.restrict : (ℝ≥0 → ℝ) → (I → ℝ)) :=
    fun I => Finset.measurable_restrict I
  have heq : (P.restrict E).map (MoT.Lev.path B) = (P E) • P.map (MoT.Lev.path B) := by
    have hfin : ∀ I : Finset ℝ≥0, IsFiniteMeasure ((P E) • P.map (fun ω (i : I) => B i ω)) :=
      fun I => Measure.smul_finite _ (measure_ne_top _ _)
    refine IsProjectiveLimit.unique
      (P := fun I : Finset ℝ≥0 => (P E) • P.map (fun ω (i : I) => B i ω)) ?_ ?_
    · intro I
      rw [Measure.map_map (hr I) hp]
      exact germ_marg_eq hB hBm hEm hE I
    · intro I
      rw [Measure.map_smul, Measure.map_map (hr I) hp]
      · rfl
      · exact (hr I).aemeasurable
  obtain ⟨C, hC, hEC⟩ := (hE 1 one_pos).2
  have hCp : MeasurableSet[MeasurableSpace.comap (MoT.Lev.path B) MeasurableSpace.pi] C := by
    have hle : (⨆ s : Iic (1 : ℝ≥0), MeasurableSpace.comap (B s) inferInstance) ≤
        MeasurableSpace.comap (MoT.Lev.path B) MeasurableSpace.pi := by
      refine iSup_le fun s => ?_
      exact ((measurable_pi_apply (s : ℝ≥0)).comp (comap_measurable (MoT.Lev.path B))).comap_le
    exact hle _ hC
  obtain ⟨A, hA, hAC⟩ := hCp
  have hCm : MeasurableSet C := by rw [← hAC]; exact hp hA
  have h := congrArg (fun μ => μ A) heq
  simp only [Measure.smul_apply, smul_eq_mul] at h
  rw [Measure.map_apply hp hA, Measure.map_apply hp hA, hAC,
    Measure.restrict_apply hCm, measure_congr (hEC.symm.inter (ae_eq_refl E)),
    inter_self, measure_congr hEC.symm] at h
  by_cases h0 : P E = 0
  · exact Or.inl h0
  · exact Or.inr ((ENNReal.mul_right_inj h0 (measure_ne_top P E)).1
      ((mul_one (P E)).trans h)).symm

#print axioms germ_zero_one

end CriticalFK.P32.LevyRegularity
