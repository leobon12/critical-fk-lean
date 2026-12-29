import CriticalFK.P864Plan
import CriticalFK.P964

/-! P1629: the two open pieces of `P550.Gap1`, for random size and for exactly n edges, from the two statements of
P551 which already speak of both kinds (`P551.Gap3 = MarkKeysStable`, `P551.Gap4 = BoundaryTypesStable`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1629
open I01

theorem keysStable_of (h : P551.MarkKeysStable) : CriticalFK.P864.Gap1 := by
  intro _ Ω _ p hp hm k
  exact Measure.ae_ae_of_ae_prod (h Ω p hp hm k)

theorem boundariesStable_of (h : P551.BoundaryTypesStable) : CriticalFK.P864.Gap2 := by
  intro _ Ω _ p hp hm k g
  filter_upwards [Measure.ae_ae_of_ae_prod (h Ω p hp hm k g)] with ω hω
  filter_upwards [hω] with m hm ha
  rcases hm with ⟨-, t, ht⟩ | hn
  · refine ⟨t, ht.mono fun j hj => ?_⟩
    simpa only [P551.boundaryType, P864.boundaryType] using hj
  · obtain ⟨j, h1, h2⟩ := (ha.and hn).exists
    exact absurd h1 h2

theorem gap1_of (h1 : P551.MarkKeysStable) (h2 : P551.BoundaryTypesStable) : CriticalFK.P550.Gap1 :=
  P864.Gap1_plan (keysStable_of h1) (boundariesStable_of h2)

/-- `P864.Gap1` holds for both kinds: `P551.Gap3` is proved. -/
theorem keysStable (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P864.Gap1 :=
  keysStable_of (P964.Gap3_of h1 h3)

#print axioms gap1_of
#print axioms keysStable
end CriticalFK.P1629
