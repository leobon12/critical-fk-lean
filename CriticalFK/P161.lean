import CriticalFK.P161PeelLaw
import CriticalFK.P161RingLimit
import CriticalFK.P161RingWords
import CriticalFK.S08StatementsPeeling
import CriticalFK.S08StatementsCauchy

/-! E5.1 and L5.10d from the disk recursion E3.3 alone. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P161
open S08

/-- E5.1, p.72. -/
theorem E5_1_of (h1 : CriticalFK.S03.E3_3) : CriticalFK.S08.E5_1 := by
  refine ⟨side_bridge, fun k hk => ?_, move_sum h1, side_sum h1, stepLaw_le_one h1,
    increment_eq_weighted h1, increment_singleton h1⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [← side_face m]
  congr 1
  push_cast; ring

/-- L5.10d, pp.72–73. -/
theorem L5_10d_of (h1 : CriticalFK.S03.E3_3) : CriticalFK.S08.L5_10d :=
  ⟨fun k _ => ⟨ringLaw_probability h1 k, ringLaw_sum S03.f k⟩, ring_runs_tendsto h1,
    ring_words_tendsto⟩

end CriticalFK.P161
