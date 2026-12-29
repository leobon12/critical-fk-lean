import CriticalFK.P31TailIntegrability

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma poissonSum_restrict_support (ν : Measure JumpSpace) {f : JumpSpace → ℝ}
    {A B : Set JumpSpace} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hf : ∀ z ∉ B, f z = 0) :
    poissonSum f (ν.restrict A) = poissonSum f (ν.restrict (A ∩ B)) := by
  unfold poissonSum
  congr 1
  · rw [← lintegral_indicator hA, ← lintegral_indicator (hA.inter hB)]
    apply congrArg ENNReal.toReal
    apply lintegral_congr
    intro z
    by_cases ha : z ∈ A <;> by_cases hb : z ∈ B <;> simp [ha, hb, hf]
  · rw [← lintegral_indicator hA, ← lintegral_indicator (hA.inter hB)]
    apply congrArg ENNReal.toReal
    apply lintegral_congr
    intro z
    by_cases ha : z ∈ A <;> by_cases hb : z ∈ B <;> simp [ha, hb, hf]

lemma poissonSum_window_integral {ν : Measure JumpSpace} {f : JumpSpace → ℝ}
    {B : Set ℝ} (hB : MeasurableSet B) {t T : ℝ≥0} (ht : t ≤ T)
    (hf : ∀ z : JumpSpace, z.2 ∉ B → f z = 0)
    (hi : IntegrableOn f (Ioc 0 T ×ˢ B) ν) :
    poissonSum f (ν.restrict (Ioc 0 t ×ˢ univ)) =
      ∫ z in {z : JumpSpace | z.1 ≤ t}, f z ∂ν.restrict (Ioc 0 T ×ˢ B) := by
  have hA : MeasurableSet {z : JumpSpace | z.1 ≤ t} :=
    measurableSet_le measurable_fst measurable_const
  have he : {z : JumpSpace | z.1 ≤ t} ∩ (Ioc 0 T ×ˢ B) = Ioc 0 t ×ˢ B := by
    ext z
    change (z.1 ≤ t ∧ (0 < z.1 ∧ z.1 ≤ T) ∧ z.2 ∈ B) ↔
      (0 < z.1 ∧ z.1 ≤ t) ∧ z.2 ∈ B
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
      exact ⟨⟨h2, h1⟩, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h2, ⟨h1, h2.trans ht⟩, h3⟩
  rw [poissonSum_restrict_support ν (measurableSet_Ioc.prod .univ)
    (MeasurableSet.univ.prod hB) (fun z hz => hf z (by simpa using hz)),
    Measure.restrict_restrict hA, he]
  simp only [prod_inter_prod, inter_univ, univ_inter]
  exact poissonSum_eq_integral (hi.mono_set (prod_mono (Ioc_subset_Ioc_right ht) le_rfl))

lemma window_integral_bound {μ : Measure JumpSpace} {f g : JumpSpace → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (t : ℝ≥0) :
    |(∫ z in {z : JumpSpace | z.1 ≤ t}, f z ∂μ) -
      ∫ z in {z : JumpSpace | z.1 ≤ t}, g z ∂μ| ≤ ∫ z, |f z - g z| ∂μ := by
  have hA : MeasurableSet {z : JumpSpace | z.1 ≤ t} :=
    measurableSet_le measurable_fst measurable_const
  rw [← integral_sub hf.integrableOn hg.integrableOn]
  calc
    _ ≤ ∫ z in {z : JumpSpace | z.1 ≤ t}, |f z - g z| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun z => f z - g z) (μ := μ.restrict {z : JumpSpace | z.1 ≤ t})
    _ ≤ ∫ z, |f z - g z| ∂μ := by
      rw [← integral_indicator hA]
      apply integral_mono ((hf.sub hg).abs.indicator hA) (hf.sub hg).abs
      intro z
      by_cases hz : z ∈ {z : JumpSpace | z.1 ≤ t}
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz]
        exact abs_nonneg _

end CriticalFK.P31
