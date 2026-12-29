import CriticalFK.P100Match

/-! P155: the geometric part of the readout sees the marks of the parent only, not its field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal Real
namespace CriticalFK.P155
open CriticalFK.S04 CriticalFK.S05 CriticalFK.P100

variable (ds ds' : DiskState) {x y : ℂ}

theorem s_chart : parentChart ((ds', x), y) = parentChart ((ds, x), y) := rfl

theorem s_trace : parentTrace ((ds', x), y) = parentTrace ((ds, x), y) := by
  funext g s; unfold parentTrace; rw [s_chart ds ds']

theorem s_compl : complementAt ((ds', x), y) = complementAt ((ds, x), y) := by
  funext g s; unfold complementAt; rw [s_trace ds ds']

theorem s_is : IsTargetComponent ((ds', x), y) = IsTargetComponent ((ds, x), y) := by
  funext g s U; unfold IsTargetComponent; rw [s_compl ds ds']

theorem s_target : targetComponent ((ds', x), y) = targetComponent ((ds, x), y) := by
  classical
  funext g s
  have k : ∀ {p q : Set ℂ → Prop}, p = q → (if h : ∃! U, p U then h.exists.choose else ∅) = if h : ∃! U, q U then h.exists.choose else ∅ := by
    rintro p _ rfl; rfl
  exact k (congrFun (congrFun (s_is ds ds') g) s)

theorem s_birth : birthTime ((ds', x), y) = birthTime ((ds, x), y) := by
  funext g q; unfold birthTime; rw [s_target ds ds']

theorem s_region : bornRegion ((ds', x), y) = bornRegion ((ds, x), y) := by
  funext g q; unfold bornRegion; rw [s_compl ds ds', s_birth ds ds']

open Classical in
/-- The side of a cut, from its time and the parent chart. -/
def sideOf (g : Geometry) (q : ℂ) (s : ℝ≥0) (f : SphereMap) : Bool :=
  if h : ∃ n a, g.excursion n = some (a, s) then
    decide (g.driver ((S05.startOf g h + s) / 2) - g.force ((S05.startOf g h + s) / 2) < 0)
  else decide (∀ᶠ u in 𝓝[<] (s : ℝ), (QuantumZipper.fwdMap (fun t => g.driver t.toNNReal) u
    (value (IGBlueprint.InverseOn f half (pt q)))).re < 0)

theorem side_eq (d : MarkedD) : birthSide d = fun g q => sideOf g q (birthTime d g q).toNNReal (parentChart d) := rfl

theorem s_side : birthSide ((ds', x), y) = birthSide ((ds, x), y) := by
  rw [side_eq, side_eq, s_birth ds ds', s_chart ds ds']

theorem s_cuts : Cuts ((ds', x), y) = Cuts ((ds, x), y) := by
  funext g q; unfold Cuts; rw [s_birth ds ds', s_region ds ds', s_target ds ds']

theorem s_tip : tipPrime ((ds', x), y) = tipPrime ((ds, x), y) := by
  funext g s f; unfold tipPrime; rw [s_chart ds ds']

theorem s_times : incomingTimes ((ds', x), y) = incomingTimes ((ds, x), y) := by
  funext g c; unfold incomingTimes; rw [s_trace ds ds']

end CriticalFK.P155
