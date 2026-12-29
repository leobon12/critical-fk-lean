import CriticalFK.P474AEClock

/-! Raw splits identify the whole path almost
everywhere in time; individual exceptional times are not read from this identity. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474

/-- Identification of the length path from its almost-everywhere raw splits. -/
theorem length_path_of {d : S05.MarkedD} {g : S05.Geometry} {z : S05.LengthPath}
    (hz : ∀ᵐ t : ℝ, 0 < t → z.val t.toNNReal = P475.rawSplit 2 d g t.toNNReal) :
    P475.pathReadout 2 d g = z := P475.pathReadout_of hz

theorem length_path_two_of
    (lengthReadout_two : ∀ d g, S05.lengthReadout 2 d g = P475.pathReadout 2 d g)
    {d : S05.MarkedD} {g : S05.Geometry} {z : S05.LengthPath}
    (hz : ∀ᵐ t : ℝ, 0 < t → z.val t.toNNReal = P475.rawSplit 2 d g t.toNNReal) :
    S05.lengthReadout 2 d g = z := (lengthReadout_two d g).trans (length_path_of hz)

theorem pathReadout_rep_of_nonzero {γ : ℝ} {d : S05.MarkedD} {g : S05.Geometry}
    (hn : ∃ t, (P475.pathReadout γ d g).val t ≠ 0) :
    AERep (P475.rawSplit γ d g) (P475.pathReadout γ d g) := by
  by_cases h : ∃ z, AERep (P475.rawSplit γ d g) z
  · change AERep _ (if h : ∃ z, AERep (P475.rawSplit γ d g) z then h.choose else _)
    rw [dite_eq_left h]
    exact h.choose_spec
  · have he : P475.pathReadout γ d g = S05.constantLengths 0 := dite_eq_right h
    obtain ⟨t, ht⟩ := hn
    exact (ht (by rw [he]; rfl)).elim

/-- A positive observed split is a raw split only almost everywhere in time. -/
theorem pathReadout_nonzero_ae (γ : ℝ) (d : S05.MarkedD) (g : S05.Geometry) :
    ∀ᵐ t : ℝ, 0 < t → (P475.pathReadout γ d g).val t.toNNReal ≠ 0 →
      (t.toNNReal : ℝ≥0∞) < S05.duration γ d g ∧
      (P475.pathReadout γ d g).val t.toNNReal =
        S05.splitAt γ d g (S05.completeAt γ d g t.toNNReal) := by
  by_cases h : ∃ t, (P475.pathReadout γ d g).val t ≠ 0
  · filter_upwards [pathReadout_rep_of_nonzero h] with t ht hp hn
    have he := ht hp
    by_cases hT : (t.toNNReal : ℝ≥0∞) < S05.duration γ d g
    · exact ⟨hT, by simpa only [P475.rawSplit, hT, ite_true] using he⟩
    · exact (hn (by simpa only [P475.rawSplit, hT, ite_false] using he)).elim
  · exact Eventually.of_forall fun t _ ht => (h ⟨t.toNNReal, ht⟩).elim

theorem pathReadout_zero_after {γ : ℝ} {d : S05.MarkedD} {g : S05.Geometry}
    {s : ℝ≥0} (hs : S05.duration γ d g ≤ (s : ℝ≥0∞)) :
    (P475.pathReadout γ d g).val s = 0 := by
  by_cases h : ∃ z, AERep (P475.rawSplit γ d g) z
  · obtain ⟨z, hz⟩ := h
    rw [P475.pathReadout_of hz]
    apply cadlag_eq_const_on (s := s) (t := s + 1) (c := 0) ?_ ⟨le_rfl, by simp⟩
    filter_upwards [hz] with r hr hsr _
    have hr0 : 0 < r := Real.toNNReal_pos.1 ((show 0 ≤ s from zero_le).trans_lt hsr)
    rw [hr hr0, P475.rawSplit, ite_eq_right]
    exact not_lt_of_ge (hs.trans (ENNReal.coe_le_coe.2 hsr.le))
  · have he : P475.pathReadout γ d g = S05.constantLengths 0 := dite_eq_right h
    rw [he]
    rfl

end CriticalFK.P474
