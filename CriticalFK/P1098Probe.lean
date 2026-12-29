import CriticalFK.P1098Outline
import InteractingSLE.WangWu.ReverseContactRevMean

/-! A countable selection on the original sample space. No law on raw
maps is used, and the original unconditional field law is retained. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1098
open P1020 S10 InteractingSLE.WangWu

/-- The event that a fixed point lies off a relatively closed local set
belongs to its entire recorded sigma algebra. -/
theorem OpenSide.measurable_avoids {D : DiskSample} (N : OpenSide D)
    {z : ℂ} (hz : z ∈ H) : MeasurableSet[N.record] {ω | z ∉ N.B ω} := by
  have h := @measurableSet_disjoint_of_relClosed D.Ω N.record N.B
    N.local_set.meas N.local_set.rel {z} (isCompact_singleton) (singleton_subset_iff.mpr hz)
  simpa only [disjoint_singleton_left] using h

/-- One rational point survives on a set of positive measure. -/
theorem OpenSide.positive_probe {D : DiskSample} (N : OpenSide D)
    (hG : 0 < D.P N.G) :
    ∃ a b : ℚ, 0 < (ratPt a b).im ∧
      0 < D.P (N.G ∩ {ω | ratPt a b ∉ N.B ω}) := by
  let E : ℚ × ℚ → Set D.Ω := fun q => N.G ∩ {ω | ratPt q.1 q.2 ∈ H \ N.B ω}
  have hcover : N.G ≤ᵐ[D.P] ⋃ q, E q := by
    filter_upwards [N.connected] with ω hc hω
    obtain ⟨z, hz⟩ := (hc hω).1
    obtain ⟨a, b, hab⟩ := exists_ratPt_mem (N.local_set.rel ω).2 hz
    exact mem_iUnion.mpr ⟨(a, b), hω, hab⟩
  have hp : D.P (⋃ q, E q) ≠ 0 := ne_of_gt (hG.trans_le (measure_mono_ae hcover))
  obtain ⟨q, hq⟩ := exists_measure_pos_of_not_measure_iUnion_null hp
  obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero (ne_of_gt hq)
  have hz : 0 < (ratPt q.1 q.2).im := hω.2.1
  refine ⟨q.1, q.2, hz, hq.trans_le (measure_mono ?_)⟩
  exact fun _ h => ⟨h.1, h.2.2⟩

/-- Retain the full local-set record and intersect only its success flag
with the fixed-probe event. -/
def OpenSide.probe {D : DiskSample} (N : OpenSide D) (z : ℂ)
    (hz : 0 < z.im) : SideProbe D where
  chart := N.chart
  conformal := N.conformal
  record := N.record
  G := N.G ∩ {ω | z ∉ N.B ω}
  B := N.B
  g := N.g
  v := N.v
  z := z
  z_inside := hz
  σ := N.σ
  sign := N.sign
  local_set := N.local_set
  success := N.success.inter (N.measurable_avoids hz)
  avoids := ae_of_all _ fun _ h => h.2
  bound := by
    filter_upwards [N.bound] with ω hω hG y hy
    exact hω hG.1 y (connectedComponentIn_subset _ _ hy)
  endpoint := by
    filter_upwards [N.connected, N.endpoint] with ω hc he hG
    rw [(hc hG.1).2.connectedComponentIn ⟨hz, hG.2⟩]
    exact he hG.1

/-- The deterministic probe required by P1020, with a rational witness. -/
theorem sideProbe_of_openSide (D : DiskSample) (N : OpenSide D)
    (hG : 0 < D.P N.G) : ∃ M : SideProbe D, 0 < D.P M.G := by
  obtain ⟨a, b, hz, hpos⟩ := N.positive_probe hG
  exact ⟨N.probe (ratPt a b) hz, hpos⟩

#print axioms sideProbe_of_openSide
#print axioms InteractingSLE.WangWu.measurableSet_disjoint_of_relClosed
#print axioms InteractingSLE.WangWu.exists_ratPt_mem
end CriticalFK.P1098
