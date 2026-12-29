import CriticalFK.P286Core

/-! P286, 19: the uniqueness of `P286Core`, for sets of the information only. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {D : Type} [MeasurableSpace D] {ℓ : D → ℝ≥0∞}

/-- **Uniqueness**: two finite measures which agree on these events agree on all sets of the information. -/
theorem unique' (hℓ : Measurable ℓ) {k : ℝ → D → D} (hk : ∀ q, Measurable (k q)) (hkk : ∀ q t : ℝ, q ≤ t → ∀ x, k q (k t x) = k q x)
    {μ ν : Measure D} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hu : μ univ = ν univ)
    (h : ∀ q : ℚ, 0 < q → ∀ B, MeasurableSet B → μ {x | ENNReal.ofReal q < ℓ x ∧ k q x ∈ B} = ν {x | ENNReal.ofReal q < ℓ x ∧ k q x ∈ B})
    {J : D → D} (hJ : Measurable[info ℓ k] J) {B : Set D} (hB : MeasurableSet B) :
    μ (J ⁻¹' B) = ν (J ⁻¹' B) := by
  have hle := info_le hℓ hk
  have ht : μ.trim hle = ν.trim hle := by
    have : IsFiniteMeasure (μ.trim hle) := isFiniteMeasure_trim hle
    refine @ext_of_generate_finite D (info ℓ k) _ _ (evs ℓ k) rfl ?_ _ ?_ ?_
    · rintro _ ⟨q, hq, B, hB, rfl⟩ _ ⟨t, ht, C, hC, rfl⟩ -
      rcases le_total q t with hqt | hqt
      · refine ⟨t, ht, k q ⁻¹' B ∩ C, (hk q hB).inter hC, ?_⟩
        ext x
        have hl : ENNReal.ofReal (q : ℝ) ≤ ENNReal.ofReal (t : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hqt)
        simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, hkk q t (by exact_mod_cast hqt)]
        exact ⟨fun a => ⟨a.2.1, a.1.2, a.2.2⟩, fun a => ⟨⟨hl.trans_lt a.1, a.2.1⟩, a.1, a.2.2⟩⟩
      · refine ⟨q, hq, B ∩ k t ⁻¹' C, hB.inter (hk t hC), ?_⟩
        ext x
        have hl : ENNReal.ofReal (t : ℝ) ≤ ENNReal.ofReal (q : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hqt)
        simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, hkk t q (by exact_mod_cast hqt)]
        exact ⟨fun a => ⟨a.1.1, a.1.2, a.2.2⟩, fun a => ⟨⟨a.1, a.2.1⟩, hl.trans_lt a.1, a.2.2⟩⟩
    · rintro _ ⟨q, hq, B, hB, rfl⟩
      have hm : MeasurableSet[info ℓ k] {x | ENNReal.ofReal q < ℓ x ∧ k q x ∈ B} := MeasurableSpace.measurableSet_generateFrom ⟨q, hq, B, hB, rfl⟩
      rw [trim_measurableSet_eq hle hm, trim_measurableSet_eq hle hm]
      exact h q hq B hB
    · rw [trim_measurableSet_eq hle MeasurableSet.univ, trim_measurableSet_eq hle MeasurableSet.univ, hu]
  have hm : MeasurableSet[info ℓ k] (J ⁻¹' B) := hJ hB
  rw [← trim_measurableSet_eq hle hm, ← trim_measurableSet_eq hle hm, ht]

end CriticalFK.P286
