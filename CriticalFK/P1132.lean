import CriticalFK.P1097Plan
import CriticalFK.P1132Geom
import CriticalFK.P1132Meas

/-! P1132: selection of a component and of a chart, measurable for the
original intersection record, on a positive measurable subevent. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open MoT.S05M2 (rpt)
open scoped Classical ENNReal
namespace CriticalFK.P1132

/-- The selection with a fixed rational base point and direction. -/
def selection (D : P1020.DiskSample) (M : P1020.MarkedIntersection D) (c : ℚ × ℚ) (θ : ℚ) :
    P1097.ChartSelection D M where
  G := M.G ∩ (fun ω => D.U ⊓ M.E ω) ⁻¹' {V | Code D.U V c θ}
  measurable_G := @MeasurableSet.inter D.Ω M.record _ _ M.full.success
    (M.full.om (measurableSet_code D.U c θ))
  sub_G := inter_subset_left
  W := fun ω => MoT.S05M2.cpt (D.U ⊓ M.E ω) (rpt c)
  chart := fun ω => sel D.U (D.U ⊓ M.E ω) c θ
  measurable_W := (measurable_comp c).comp M.full.om
  measurable_chart := (measurable_sel D.U c θ).comp M.full.om
  good := ae_of_all _ fun _ hω => cert D.bounded.2 hω.2

theorem Gap1_of : P1097.Gap1 := by
  intro D M hM
  by_contra hno
  push Not at hno
  have hnull : ∀ (c : ℚ × ℚ) (θ : ℚ), D.P (selection D M c θ).G = 0 := fun c θ =>
    le_zero_iff.1 (hno (selection D M c θ))
  have hsub : ∀ᵐ ω ∂D.P, ω ∈ M.G → ω ∈ ⋃ p : (ℚ × ℚ) × ℚ, (selection D M p.1 p.2).G := by
    filter_upwards [M.arc] with ω hω hG
    obtain ⟨c, θ, h⟩ := exists_code D.bounded (hω hG)
    exact mem_iUnion.2 ⟨(c, θ), hG, h⟩
  have h0 : D.P (⋃ p : (ℚ × ℚ) × ℚ, (selection D M p.1 p.2).G) = 0 :=
    measure_iUnion_null fun p => hnull p.1 p.2
  exact absurd ((measure_mono_ae hsub).trans h0.le) (not_le.2 hM)

end CriticalFK.P1132

#print axioms CriticalFK.P1132.Gap1_of
