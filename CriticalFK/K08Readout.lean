import CriticalFK.S05DefsRun

/-! Consequences of the total critical length reader used by the switch. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.K08
open S05

/-- A right continuous version is zero at and after the raw path's lifetime. -/
theorem pathReadout_dead (γ : ℝ) (d : MarkedD) (g : Geometry) (t : ℝ≥0)
    (ht : ¬ (t : ℝ≥0∞) < duration γ d g) : (pathReadout γ d g).val t = 0 := by
  by_cases H : ∃ z : LengthPath, ∀ᵐ s : ℝ, 0 < s →
      z.val s.toNNReal = rawSplit γ d g s.toNNReal
  · rw [pathReadout_of H.choose_spec]
    refine tendsto_nhds_unique_of_frequently_eq
      (H.choose.2.isRightContinuous t) tendsto_const_nhds ?_
    rw [frequently_nhdsWithin_iff, frequently_iff]
    intro U hU
    obtain ⟨u, hu, hUu⟩ := (mem_nhdsGE_iff_exists_Ico_subset'
      (show t < t + 1 by simp)).1 (mem_nhdsWithin_of_mem_nhds hU)
    have h1 : ∃ x ∈ Ioo (t : ℝ) u,
        0 < x → H.choose.val x.toNNReal = rawSplit γ d g x.toNNReal := by
      by_contra hn
      push Not at hn
      have h0 : 0 < volume (Ioo (t : ℝ) u) := by
        rw [Real.volume_Ioo, ENNReal.ofReal_pos]
        exact sub_pos.2 (NNReal.coe_lt_coe.2 hu)
      refine h0.ne' (measure_mono_null (fun x hx => ?_) (ae_iff.1 H.choose_spec))
      simpa using hn x hx
    obtain ⟨x, hx, e⟩ := h1
    have hx0 : 0 < x := t.coe_nonneg.trans_lt hx.1
    have hc : (x.toNNReal : ℝ) = x := Real.coe_toNNReal _ hx0.le
    have a1 : t < x.toNNReal := NNReal.coe_lt_coe.1 (by rw [hc]; exact hx.1)
    have a2 : x.toNNReal < u := NNReal.coe_lt_coe.1 (by rw [hc]; exact hx.2)
    refine ⟨x.toNNReal, hUu ⟨a1.le, a2⟩, ?_, a1⟩
    rw [e hx0]
    exact ite_eq_right (not_lt.2 ((not_lt.1 ht).trans (ENNReal.coe_le_coe.2 a1.le)))
  · unfold pathReadout
    rw [dite_eq_right H]
    rfl

theorem lengthReadout_dead (γ : ℝ) (d : MarkedD) (g : Geometry) (t : ℝ≥0)
    (ht : ¬ (t : ℝ≥0∞) < duration γ d g) : (lengthReadout γ d g).val t = 0 := by
  by_cases hγ : γ = 2
  · subst γ
    rw [lengthReadout_two]
    exact pathReadout_dead 2 d g t ht
  · rw [lengthReadout_ne_two hγ]
    dsimp only
    split_ifs <;> simp_all [constantLengths]

/-- A nonzero selected path has the almost-every-time raw readings it was selected for. -/
theorem pathReadout_ae_of_ne {γ : ℝ} {d : MarkedD} {g : Geometry}
    (h : ∃ t, (pathReadout γ d g).val t ≠ 0) :
    ∀ᵐ t : ℝ, 0 < t → (pathReadout γ d g).val t.toNNReal = rawSplit γ d g t.toNNReal := by
  by_cases H : ∃ z : LengthPath, ∀ᵐ t : ℝ, 0 < t →
      z.val t.toNNReal = rawSplit γ d g t.toNNReal
  · rw [pathReadout_of H.choose_spec]
    exact H.choose_spec
  · obtain ⟨t, ht⟩ := h
    exfalso
    apply ht
    unfold pathReadout
    rw [dite_eq_right H]
    rfl

end CriticalFK.K08
