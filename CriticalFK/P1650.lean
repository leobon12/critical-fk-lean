import CriticalFK.P1382Plan
import CriticalFK.P1650Labels
import CriticalFK.P1650Joint

/-! P1650: labels and joint cylinder laws pass to the recoupling (`P1382.Gap2`). -/
namespace CriticalFK.P1650
open I01 P1382

theorem surface_clauses {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    S12.L7_2_joint_repaired (primaryExperiment x.primary) ∧ PrimaryLabels x.primary := by
  cases κ with
  | free =>
    obtain ⟨⟨⟨⟨-, -, -, -, -, h1, -, h2, -⟩, -⟩, -⟩, -⟩ := hx
    exact ⟨h1, h2⟩
  | unit n =>
    obtain ⟨⟨-, -, -, -, -, -, h1, -, h2, -⟩, -⟩ := hx
    exact ⟨h1, h2⟩

theorem Gap2_of : CriticalFK.P1382.Gap2 := by
  intro κ Ω _ x hx _
  obtain ⟨h1, h2⟩ := surface_clauses hx
  obtain ⟨-, a2⟩ := label_borel
  obtain ⟨B, hB⟩ := exists_basis_seq LabelSpace
  refine ⟨(survivalEvents x).join (tailEvents x (labelTests x B)),
    (survivalEvents_valid h1.2.2.2.1).join (tailEvents_valid (stage_measurable hx)
      (labelTests_measurable x fun c => hB.isOpen ⟨c, rfl⟩)), fun Ω' _ y r h => ?_⟩
  exact ⟨joint_of_follows (finite_measurable hx) h1 h.left, labels_of_follows hB h2 h.right⟩

end CriticalFK.P1650
#print axioms CriticalFK.P1650.Gap2_of
