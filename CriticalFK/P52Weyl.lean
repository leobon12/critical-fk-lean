import CriticalFK.P52Selector
import MoT.S03A2F
import MoT.S08KB
import QuantumZipper.Proofs.LQG.GoodSample

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01

theorem add_regular_neg {U : Window} (h : Fld U) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points U)) : h + regular U u + regular U (-u) = h := by
  have hi : LocallyIntegrableOn u (points U) := hu.locallyIntegrableOn U.isOpen.measurableSet
  ext φ
  simp only [ContinuousLinearMap.add_apply, Lib.N25_2.regular_apply hi,
    Lib.N25_2.regular_apply hi.neg, Pi.neg_apply, neg_mul, integral_neg]
  ring

theorem qArea_weyl {U : Window} (γ : ℝ) (h : Fld U) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points U)) :
    MoT.qArea γ (h + regular U u) = (MoT.qArea γ h).withDensity
      (fun z => ENNReal.ofReal (Real.exp (γ * u z))) := by
  by_cases H : ∃ μ, QuantumZipper.IsVagueLimitOn (points U) (MoT.areaSeq γ h) μ
  · obtain ⟨μ, hμ⟩ := H
    exact MoT.S03A2.qArea_unique (MoT.S03A2.Rep.weyl
      (MoT.S03A2.areaS_fits γ U) (MoT.S03A2.area_u hu)
      (MoT.S03A2.area_rep γ h) (MoT.S03A2.area_rep γ _) (MoT.qArea_eq hμ))
  · have H' : ¬ ∃ μ, QuantumZipper.IsVagueLimitOn (points U)
        (MoT.areaSeq γ (h + regular U u)) μ := by
      rintro ⟨μ, hμ⟩
      have hb := MoT.S03A2.Rep.weyl (MoT.S03A2.areaS_fits γ U)
        (MoT.S03A2.area_u hu.neg) (MoT.S03A2.area_rep γ (h + regular U u))
        (MoT.S03A2.area_rep γ _) hμ
      have he : h + regular U u + regular U (-u) = h := by
        exact add_regular_neg h hu
      rw [he] at hb
      exact H ⟨_, hb⟩
    simp [MoT.qArea, H, H']

theorem normalizedChaos_weyl {U : Window} (γ : ℝ) (h : Fld U) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points U)) :
    normalizedChaos γ (h + regular U u) = (normalizedChaos γ h).withDensity
      (fun z => ENNReal.ofReal (Real.exp (γ * u z))) := by
  rw [normalizedChaos, qArea_weyl γ h hu, ← withDensity_smul_measure]
  rfl

theorem sequenceLimit_of_ne_zero {U : Window} {h : Fld U}
    (hne : criticalChaos h ≠ 0) : ChaosSequenceLimit chaosSubsequence h (criticalChaos h) := by
  unfold criticalChaos at *
  split_ifs with H
  · exact H.choose_spec
  · exact (hne (dif_neg H)).elim

theorem normalizedChaos_local {U : Window} (n : ℕ) (h : Fld U) :
    LocalMeasure U (normalizedChaos (nearParameter n) h) := by
  have hpos : 0 < 2 * (2 - nearParameter n) := by
    dsimp [nearParameter]
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hc : (ENNReal.ofReal (2 * (2 - nearParameter n)))⁻¹ < ⊤ :=
    ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hpos)
  refine ⟨?_, fun K hK hKU => ?_⟩
  · simp only [normalizedChaos, Measure.smul_apply, smul_eq_mul,
      (MoT.S08K.area_basic _ h).1, mul_zero]
  · exact ENNReal.mul_lt_top hc ((MoT.S08K.area_basic _ h).2 K hK hKU)

theorem sequenceLimit_weyl {U : Window} {h : Fld U} {μ : Measure ℂ}
    (H : ChaosSequenceLimit chaosSubsequence h μ) {u : ℂ → ℝ}
    (hum : Measurable u) (hu : ContinuousOn u (points U)) :
    ChaosSequenceLimit chaosSubsequence (h + regular U u)
      (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (2 * u z)))) := by
  refine ⟨⟨withDensity_absolutelyContinuous _ _ H.1.1, ?_⟩, ?_⟩
  · intro K hK hKU
    exact QuantumZipper.GoodSample.withDensity_lt_top hK (H.1.2 K hK hKU)
      ((continuousOn_const.mul hu).rexp.mono hKU)
  · intro φ hφ
    have hc := nearParameter_tendsto.comp chaosSubsequence_strictMono.tendsto_atTop
    have he : ∀ K : Set ℂ, IsCompact K → K ⊆ points U → ∀ ε > 0,
        ∀ᶠ n in atTop, ∀ z ∈ K,
          |nearParameter (chaosSubsequence n) * u z - 2 * u z| < ε := by
      intro K hK hKU ε hε
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hu.mono hKU)
      have hδ : 0 < ε / (max B 0 + 1) := by positivity
      filter_upwards [hc.eventually (Metric.ball_mem_nhds 2 hδ)] with n hn z hz
      have hn' : |nearParameter (chaosSubsequence n) - 2| < ε / (max B 0 + 1) := hn
      have hz' : |u z| ≤ max B 0 := (hB z hz).trans (le_max_left _ _)
      rw [← sub_mul, abs_mul]
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz' (abs_nonneg _))
      have := (lt_div_iff₀ (show 0 < max B 0 + 1 by positivity)).mp hn'
      nlinarith [abs_nonneg (nearParameter (chaosSubsequence n) - 2)]
    have ht := QuantumZipper.GoodSample.tendsto_integral_exp_mul U.isOpen
      (νs := fun n => normalizedChaos (nearParameter (chaosSubsequence n)) h)
      (ν := μ) (Eventually.of_forall (fun n => (normalizedChaos_local _ h).2))
      (fun f hf hfc hfU => H.2 ⟨f, hf⟩ ⟨hfc, hfU⟩)
      (continuousOn_const.mul hu)
      (Eventually.of_forall (fun n => continuousOn_const.mul hu)) he
      φ.continuous hφ.1 hφ.2
    have hw (c : ℝ) (ν : Measure ℂ) :
        (∫ z, φ z ∂ν.withDensity (fun z => ENNReal.ofReal (Real.exp (c * u z)))) =
          ∫ z, Real.exp (c * u z) * φ z ∂ν :=
      QuantumZipper.GoodSample.integral_withDensity_ofReal
        (Real.measurable_exp.comp (measurable_const.mul hum)) (fun z => Real.exp_nonneg _) φ
    simp_rw [normalizedChaos_weyl _ _ hu, hw]
    exact ht

theorem criticalChaos_weyl {U : Window} (h : Fld U) {u : ℂ → ℝ}
    (hum : Measurable u) (hu : ContinuousOn u (points U)) :
    criticalChaos (h + regular U u) = (criticalChaos h).withDensity
      (fun z => ENNReal.ofReal (Real.exp (2 * u z))) := by
  by_cases H : ∃ μ, ChaosSequenceLimit chaosSubsequence h μ
  · have Hh : ChaosSequenceLimit chaosSubsequence h (criticalChaos h) := by
      simpa only [criticalChaos, dite_eq_left H] using H.choose_spec
    exact criticalChaos_eq (sequenceLimit_weyl Hh hum hu)
  · have H' : ¬ ∃ μ, ChaosSequenceLimit chaosSubsequence (h + regular U u) μ := by
      rintro ⟨μ, hμ⟩
      have hb := sequenceLimit_weyl hμ hum.neg hu.neg
      have he : h + regular U u + regular U (-u) = h := by
        exact add_regular_neg h hu
      rw [he] at hb
      exact H ⟨_, hb⟩
    simp [criticalChaos, H, H']

#print axioms qArea_weyl
#print axioms criticalChaos_weyl
end CriticalFK.P52
