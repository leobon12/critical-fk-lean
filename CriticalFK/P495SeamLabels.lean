import CriticalFK.P495RingLabels

/-! P495: the two normalized boundary clocks meet at the same sphere point. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P495
open S48 S08 S04 ST3

theorem RecordGood.circleLength {r : CutRecord} (hr : RecordGood r) (side : Bool) :
    CircleLength (pairDisk (recordPair r) side).2.2 r.2.1.1.1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hf, ht, -⟩ := hr.valid.1
  cases side
  · exact hf
  · exact ht

theorem record_side_label {r : CutRecord} (hr : RecordGood r) (side : Bool) (u v : ℝ) :
    (sideDisk (recordPair r) side u).label v =
      boundaryLabel (pairDisk (recordPair r) side).2.2 (-1) (u + v) := by
  rw [sideDisk_label hr.valid.1.1]
  exact P114.label_add hr.valid.1.1 (hr.circleLength side) (by norm_num [boundaryCircle]) u v

theorem record_labels_match {r : CutRecord} (hr : RecordGood r)
    (H₀ H₁ : Sphere ≃ₜ Sphere)
    (h₀ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H₀ (OnePoint.some z) = closureExtension (r.2.2.1 false) z)
    (h₁ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H₁ (OnePoint.some z) = closureExtension (r.2.2.1 true) z)
    (u v : ℝ) :
    H₀ (OnePoint.some ((sideDisk (recordPair r) false u).label v)) =
      H₁ (OnePoint.some ((sideDisk (recordPair r) true (r.2.1.2.2 - u)).label (-v))) := by
  rw [record_side_label hr, record_side_label hr]
  have hx : (-1 : ℂ) ∈ boundaryCircle := by norm_num [boundaryCircle]
  rw [h₀ _ (Metric.sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (P91.label_mem _ hx _))),
    h₁ _ (Metric.sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (P91.label_mem _ hx _)))]
  have hh := hr.valid.1.2.2.2.2.2.2.2.2.2.2.2 (u + v)
  convert hh using 1 <;> dsimp [pairDisk, recordPair] <;> congr 2 <;> ring

#print axioms record_labels_match
end CriticalFK.P495
