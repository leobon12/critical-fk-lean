import CriticalFK.P47Approximation
import CriticalFK.P47RadialConvergence

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P47
open S01

theorem cutoff_error_probability {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {M : Ω → Measure ℂ} (hM : Measurable M)
    (hgood : ∀ᵐ ω ∂P, LocalMeasure deletedPlane (M ω) ∧ M ω univ < ⊤)
    {g : ℂ → ℝ} (hg : Continuous g) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ z, ‖g z‖ ≤ B) {K : ℝ} {χ : C(ℂ, ℝ)}
    (hχ : EqOn χ 1 (centralSlab K)) (hχ01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    {s ε C : ℝ} (hs : 0 < s) (hε : 0 < ε) (hC : 0 ≤ C)
    (H : Moment P s (fun ω => M ω (cylinderTail K)) ≤ ENNReal.ofReal C) :
    P.real {ω | ε ≤ ‖(∫ z, g z ∂M ω) - ∫ z, g z * χ z ∂M ω‖} ≤
      C / (ε / B) ^ s := by
  have hb : P.real {ω | ε ≤ ‖(∫ z, g z ∂M ω) - ∫ z, g z * χ z ∂M ω‖} ≤
      P.real {ω | ε / B ≤ (M ω (cylinderTail K)).toReal} := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hgood] with ω hω hεω
    have hh := cutoff_error hω.1 hω.2 hg hB.le hbound hχ hχ01
    change ε ≤ |(∫ z, g z ∂M ω) - ∫ z, g z * χ z ∂M ω| at hεω
    exact (div_le_iff₀ hB).2 (by nlinarith [hεω.trans hh])
  exact hb.trans (fractional_markov
    ((Measure.measurable_coe (measurableSet_cylinderTail K)).comp hM) hs
    (div_pos hε hB) hC H)

theorem compactified_of_local_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℝ → Ω → Measure ℂ} {M : Ω → Measure ℂ}
    (hm : ∀ γ, Measurable (m γ)) (hM : Measurable M)
    (hmg : ∀ᶠ γ in 𝓝[<] (2 : ℝ), ∀ᵐ ω ∂P,
      LocalMeasure deletedPlane (m γ ω) ∧ m γ ω univ < ⊤)
    (hMg : ∀ᵐ ω ∂P, LocalMeasure deletedPlane (M ω) ∧ M ω univ < ⊤)
    (hloc : LocalWeakInProbability P (𝓝[<] 2) deletedPlane m M)
    {s C : ℝ} (hs : 0 < s) (hC : 0 < C)
    (htail : ∀ K : ℝ, 2 ≤ K →
      (∀ᶠ γ in 𝓝[<] 2, Moment P s (fun ω => m γ ω (cylinderTail K)) ≤
        ENNReal.ofReal (C * K ^ (-1 / 2 : ℝ))) ∧
      Moment P s (fun ω => M ω (cylinderTail K)) ≤
        ENNReal.ofReal (C * K ^ (-1 / 2 : ℝ))) :
    CompactifiedConvergence P (𝓝[<] 2) m M := by
  refine ⟨hmg.mono fun γ hγ => ⟨(hm γ).aemeasurable, hγ.mono fun _ h => h.2⟩,
    hM.aemeasurable, hMg.mono fun _ h => h.2, ?_⟩
  intro φ
  let g : ℂ → ℝ := fun z => φ (pt z)
  have hg : Continuous g := φ.continuous.comp (show Continuous pt from OnePoint.continuous_coe)
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
  let B := |B₀| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hbound : ∀ z, ‖g z‖ ≤ B := fun z => (hB₀ (pt z) (mem_univ _)).trans
    (by dsimp [B]; linarith [le_abs_self B₀])
  choose χ hχ hχcc hχU hχ01 using continuous_cutoff
  let f : ℝ → C(ℂ, ℝ) := fun K => ⟨fun z => g z * χ K z, hg.mul (χ K).continuous⟩
  have hfcc K : HasCompactSupport (f K) := (hχcc K).mul_left
  have hfU K : tsupport (f K) ⊆ points deletedPlane :=
    tsupport_mul_subset_right.trans (hχU K)
  apply inMeasure_of_approximations
    (ZK := fun K γ ω => ∫ z, f K z ∂m γ ω)
    (LK := fun K ω => ∫ z, f K z ∂M ω)
  · exact fun K _ => (hloc (f K) ⟨hfcc K, hfU K⟩).2.2
  · intro ε hε
    refine ⟨fun K => C * K ^ (-1 / 2 : ℝ) / (ε / B) ^ s, ?_, ?_⟩
    · have ht : Tendsto (fun K : ℝ => K ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
        convert tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 1 <;> ring
      simpa using (ht.const_mul C).div_const ((ε / B) ^ s)
    · intro K hK
      have hc : 0 ≤ C * K ^ (-1 / 2 : ℝ) := mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _)
      filter_upwards [hmg, (htail K hK).1] with γ hγ ht
      constructor
      · exact cutoff_error_probability (hm γ) hγ hg hB hbound (hχ K) (hχ01 K) hs hε hc ht
      · have he := cutoff_error_probability hM hMg hg hB hbound (hχ K) (hχ01 K)
          hs hε hc (htail K hK).2
        simpa only [f, ContinuousMap.coe_mk, g, norm_sub_rev] using he

theorem shape_compactified (hE : S01.E2_1) (hT : S01.U2_3_Tail) :
    CompactifiedConvergence shapeLaw (𝓝[<] 2)
      (fun γ => shapeMeasure γ (drift γ)) criticalCylinderMeasure ∧
    CompactifiedConvergence shapeLaw (𝓝[<] 2)
      (fun γ => shapeMeasure γ 0) criticalCylinderMeasure := by
  have hf := nearTwo_to_eventually (subcritical_finite hT)
  have hmg : ∀ᶠ γ in 𝓝[<] (2 : ℝ),
      (∀ᵐ ω ∂shapeLaw, LocalMeasure deletedPlane (shapeMeasure γ (drift γ) ω) ∧
        shapeMeasure γ (drift γ) ω univ < ⊤) ∧
      (∀ᵐ ω ∂shapeLaw, LocalMeasure deletedPlane (shapeMeasure γ 0 ω) ∧
        shapeMeasure γ 0 ω univ < ⊤) := by
    filter_upwards [hf, nearTwo_eventually] with γ hf hγ
    exact ⟨hf.1.mono fun ω h => ⟨normalizedChaos_local hγ.2 _, h.2⟩,
      hf.2.mono fun ω h => ⟨normalizedChaos_local hγ.2 _, h⟩⟩
  have hMg : ∀ᵐ ω ∂shapeLaw, LocalMeasure deletedPlane (criticalCylinderMeasure ω) ∧
      criticalCylinderMeasure ω univ < ⊤ := by
    filter_upwards [criticalCylinder_good hE P44.U2_2_Coupling_of,
      critical_positiveFinite hE hT] with ω hg hf
    exact ⟨hg.2.1, hf.2⟩
  obtain ⟨γ₀, hγ₀, s, hs, C, hC, H⟩ := hT
  constructor
  · apply compactified_of_local_tail (fun γ => measurable_shapeMeasure γ (drift γ))
      (measurable_criticalCylinderMeasure measurable_lateralCritical)
      (hmg.mono fun _ h => h.1) hMg (shape_localWeak hE drift_tendsto) hs.1 hC
    intro K hK
    exact ⟨nearTwo_to_eventually ⟨γ₀, hγ₀, fun γ hγ => ((H K hK).1 γ hγ).1⟩, (H K hK).2⟩
  · apply compactified_of_local_tail (fun γ => measurable_shapeMeasure γ 0)
      (measurable_criticalCylinderMeasure measurable_lateralCritical)
      (hmg.mono fun _ h => h.2) hMg (shape_localWeak hE tendsto_const_nhds) hs.1 hC
    intro K hK
    exact ⟨nearTwo_to_eventually ⟨γ₀, hγ₀, fun γ hγ => ((H K hK).1 γ hγ).2⟩, (H K hK).2⟩

end CriticalFK.P47
