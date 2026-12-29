import CriticalFK.P475Repair

/-! The only interface to the old readout
is the equation `lengthReadout_two` in the auxiliary theorem below. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S05

/-- Right continuity determines the value at the beginning of an a.e. zero tail. -/
theorem cadlag_zero_at_of_ae {z : ℝ≥0 → Split} (hz : IsCadlag z) (t : ℝ≥0)
    (h : ∀ᵐ x : ℝ, (t : ℝ) < x → z x.toNNReal = 0) : z t = 0 := by
  refine tendsto_nhds_unique_of_frequently_eq (hz.isRightContinuous t)
    (show Tendsto (fun _ : ℝ≥0 => (0 : Split)) (𝓝[>] t) (𝓝 0) from tendsto_const_nhds) ?_
  rw [frequently_nhdsWithin_iff, frequently_iff]
  intro U hU
  obtain ⟨u, hu, hUu⟩ :=
    (mem_nhdsGE_iff_exists_Ico_subset' (show t < t + 1 by simp)).1
      (mem_nhdsWithin_of_mem_nhds hU)
  have hvol : 0 < volume (Ioo (t : ℝ) u) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.2 (NNReal.coe_lt_coe.2 hu)
  have he : ∃ x ∈ Ioo (t : ℝ) u, z x.toNNReal = 0 := by
    by_contra hn
    push Not at hn
    refine hvol.ne' (measure_mono_null (fun x hx => ?_) (ae_iff.1 h))
    exact fun he => hn x hx (he hx.1)
  obtain ⟨x, hx, he⟩ := he
  have hx0 : 0 < x := t.coe_nonneg.trans_lt hx.1
  have hc : (x.toNNReal : ℝ) = x := Real.coe_toNNReal _ hx0.le
  have ha : t < x.toNNReal := NNReal.coe_lt_coe.1 (by rw [hc]; exact hx.1)
  have hb : x.toNNReal < u := NNReal.coe_lt_coe.1 (by rw [hc]; exact hx.2)
  exact ⟨x.toNNReal, hUu ⟨ha.le, hb⟩, he, ha⟩

theorem pathReadout_zero_after (γ : ℝ) (d : MarkedD) (g : Geometry) (t : ℝ≥0)
    (ht : duration γ d g ≤ (t : ℝ≥0∞)) :
    (P475.pathReadout γ d g).val t = 0 := by
  by_cases H : ∃ z : LengthPath,
      ∀ᵐ x : ℝ, 0 < x → z.val x.toNNReal = P475.rawSplit γ d g x.toNNReal
  · obtain ⟨z, hz⟩ := H
    rw [P475.pathReadout_of hz]
    apply cadlag_zero_at_of_ae z.property t
    filter_upwards [hz] with x hx htx
    rw [hx (t.coe_nonneg.trans_lt htx), P475.rawSplit,
      ite_eq_right (not_lt.2 (ht.trans (ENNReal.coe_le_coe.2
        (NNReal.le_toNNReal_of_coe_le htx.le))))]
  · rw [P475.pathReadout, dite_eq_right H]
    rfl

/-- Identification of the critical exploration length path needs only the
raw split at almost every positive time. -/
theorem exploration_length_path {d : MarkedD} {g : Geometry} {z : LengthPath}
    (h : ∀ᵐ t : ℝ, 0 < t →
      z.val t.toNNReal = P475.rawSplit 2 d g t.toNNReal) :
    P475.pathReadout 2 d g = z := P475.pathReadout_of h

/-- Switch interface. -/
theorem critical_length_path_of_ae
    (lengthReadout_two : ∀ (d : MarkedD) (g : Geometry),
      lengthReadout 2 d g = P475.pathReadout 2 d g)
    {d : MarkedD} {g : Geometry} {z : LengthPath}
    (h : ∀ᵐ t : ℝ, 0 < t →
      z.val t.toNNReal = P475.rawSplit 2 d g t.toNNReal) :
    lengthReadout 2 d g = z :=
  (lengthReadout_two d g).trans (exploration_length_path h)

end CriticalFK.P469

#print axioms CriticalFK.P469.pathReadout_zero_after
#print axioms CriticalFK.P469.critical_length_path_of_ae
