import CriticalFK.P38PointBranch

/-! The label of a random layer at the cell of a random point is Borel. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P975

attribute [local irreducible] S10.cellIndexAt

variable {Ω : Type} [MeasurableSpace Ω]

theorem read_label {A : Ω → S10.Layer} {i : Ω → ℕ} (hA : Measurable A) (hi : Measurable i) :
    Measurable fun ω => (A ω).label (i ω) := by
  have h : Measurable fun p : ℕ × S10.Layer => p.2.label p.1 :=
    measurable_from_prod_countable_right fun n => P202.measurable_label_apply n
  exact h.comp (hi.prodMk hA)

theorem read_index (U : Window) {A : Ω → S10.Layer} {z : Ω → ℂ} (hA : Measurable A)
    (hz : Measurable z) : Measurable fun ω => S10.cellIndexAt U (A ω) (z ω) := by
  have h0 : Measurable fun ω => ((U, A ω), z ω) := (measurable_const.prodMk hA).prodMk hz
  exact P38.measurable_cellIndexAt.comp h0

theorem label_read (U : Window) {A : Ω → S10.Layer} {z : Ω → ℂ} (hA : Measurable A)
    (hz : Measurable z) :
    Measurable fun ω => (A ω).label (S10.cellIndexAt U (A ω) (z ω)) :=
  read_label hA (read_index U hA hz)

end CriticalFK.P975
