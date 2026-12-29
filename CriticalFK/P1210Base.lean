import CriticalFK.P1065Defs
import CriticalFK.P1210Record

/-! The base half of an overlap on the fibres over its base record. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1210
open S10 P801 P1018 P1065 IGBlueprint.Lib.N22_1Fin

theorem childWindow_le (S : WallSystem) (W : S10.Wall) (s : Side) :
    childWindow S W s ≤ sideWindow W s :=
  interior_mono fun _ ⟨_, _, _, h, hz⟩ => h.2.2 hz

/-- The base half: the fibres over the base record, on which it stays valid. -/
theorem base_fibre (d : Overlap) {P : Measure d.Ω} (hB : IsBase d P) :
    ∃ κ : d.Ω → Measure d.Ω, Fibres d.base P κ ∧ (∀ᵐ x ∂P, IsBase d (κ x)) ∧
      ∀ᵐ ω ∂P, Anch (d.U ω) := by
  have := hB.probability
  obtain ⟨κ, hκ⟩ := exists_fibres d.base P hB.full_base.le hB.base_generated
  have aU : ∀ᵐ ω ∂P, LQGMetric.ZBAdmissible (d.U ω) :=
    hB.valid.mono fun ω h => P206.side_admissible (h.1.1 _ h.2).1 d.side
  have f1 := full_fibre d.base d.base hκ le_rfl hB.base_generated hB.full_base
    (aU.mono fun _ h => anch_of_le h le_rfl)
  have f2 := full_fibre d.base d.child hκ hB.base_le hB.child_generated hB.full_child (by
    filter_upwards [aU, hB.layer] with ω h hl
    refine anch_of_le h ?_
    rw [hl.1]
    exact childWindow_le _ _ _)
  refine ⟨κ, hκ, ?_, aU.mono fun _ h => anch_of_le h le_rfl⟩
  filter_upwards [f1, f2, hκ.ae _ hB.valid, hκ.ae _ hB.mean, hκ.ae _ hB.layer]
    with x f1 f2 f5 f6 f7
  exact ⟨hκ.prob x, hB.measurable_system, hB.measurable_heights, hB.measurable_wall,
    hB.base_le, hB.base_generated, hB.child_generated, f5, f1, f2, f6, f7⟩

end CriticalFK.P1210
