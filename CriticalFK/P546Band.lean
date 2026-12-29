import CriticalFK.P546Within
import CriticalFK.P372Lower

/-! P546 (K39). One band: its costs see only walks in a compact, where the local edge mesh is a mesh. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P546
open S17

variable {Ω : Type*} {O : Window} {W : ℕ → Type*} {E : PassageData Ω O W} {g : S15.ShellGeometry} {s : S15.Shell}

/-- The input restricted to the closed envelope of the band. -/
def bandData (E : PassageData Ω O W) (g : S15.ShellGeometry) (s : S15.Shell) : PassageData Ω O W :=
  within E fun _ _ => P372.envelope O g s

theorem winds_envelope (hb : OrdinaryBand O g s) {γ : C(unitInterval, O)} (h : Winds g s γ) :
    range γ ⊆ P372.envelope O g s := by
  have hcl : 0 ≤ g.clearance * s.radius := (mul_pos hb.1.1 hb.2.1).le
  rintro _ ⟨u, rfl⟩
  have := h.2.2.2.1 u
  exact ⟨by rw [sub_mul]; linarith, by rw [add_mul]; linarith⟩

theorem bandData_winding (hb : OrdinaryBand O g s) (ω : Ω) (j : ℕ) :
    windingCost (bandData E g s) ω j g s = windingCost E ω j g s :=
  le_antisymm (le_iInf fun w => le_iInf fun h => le_iInf fun hw =>
      iInf_le_of_le w (iInf_le_of_le ⟨h, winds_envelope hb hw⟩ (iInf_le_of_le hw le_rfl)))
    (le_iInf fun w => le_iInf fun h => le_iInf fun hw => iInf_le_of_le w (iInf_le_of_le h.1 (iInf_le_of_le hw le_rfl)))

theorem bandData_traversal (ω : Ω) (j : ℕ) :
    traversalCost (bandData E g s) ω j g s = traversalCost E ω j g s :=
  le_antisymm (le_iInf fun w => le_iInf fun h => le_iInf fun hw =>
      iInf_le_of_le w (iInf_le_of_le ⟨h, by rintro _ ⟨u, rfl⟩; exact hw.2.2 u⟩ (iInf_le_of_le hw le_rfl)))
    (le_iInf fun w => le_iInf fun h => le_iInf fun hw => iInf_le_of_le w (iInf_le_of_le h.1 (iInf_le_of_le hw le_rfl)))

theorem bandData_mesh (hl : OrderedWalkLaws E) (hb : OrdinaryBand O g s) {ω : Ω} (h : LocalEdgeMesh E ω) :
    VanishingEdgeMesh (bandData E g s) ω := within_mesh hl h (P372.isCompact_envelope hb)

/-- `P372.winding_witness` at all late stages, from the local edge mesh. -/
theorem winding_witness (hpos : E.PositiveUnits) (hl : OrderedWalkLaws E) (hb : OrdinaryBand O g s) {ω : Ω}
    (h : LocalEdgeMesh E ω) : ∀ᶠ j in atTop, ∀ t : ℝ≥0∞, normalizedWinding E g s j ω < t →
      ∃ w : W j, E.available ω j w ∧ range (E.draw ω j w) ⊆ P372.envelope O g s ∧
        (E.draw ω j w 0, E.draw ω j w 1) ∈ P372.farPairs O g s ∧ E.cost ω j w ≤ t := by
  filter_upwards [bandData_mesh hl hb h _ (half_pos (P372.band_pos hb).1)] with j hj t ht
  obtain ⟨w, h1, h2, h3, h4⟩ := P372.winding_witness (E := bandData E g s) hpos (within_laws hl) hb hj (t := t)
    (by rw [normalizedWinding, bandData_winding hb]; exact ht)
  exact ⟨w, h1.1, h2, h3, h4⟩

theorem bandData_reader [MeasurableSpace Ω] (h : MeasurableReader E) (hb : OrdinaryBand O g s) :
    MeasurableReader (bandData E g s) := by
  refine ⟨h.1, fun j w => ?_, h.2.2⟩
  have hc := (P372.isCompact_envelope hb).isClosed
  obtain ⟨T, hT, hTd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  have he : {ω | (bandData E g s).available ω j w} =
      {ω | E.available ω j w} ∩ ⋂ t ∈ T, {ω | E.draw ω j w t ∈ P372.envelope O g s} := by
    ext ω
    simp only [mem_inter_iff, mem_iInter]
    refine and_congr_right fun _ => ⟨fun h t _ => h ⟨t, rfl⟩, fun h => ?_⟩
    rintro _ ⟨u, rfl⟩
    exact (hc.preimage (E.draw ω j w).continuous).closure_subset_iff.2 h (hTd u)
  rw [he]
  exact (h.2.1 j w).inter (MeasurableSet.biInter hT fun t _ => h.2.2.2.1 j w t hc.measurableSet)

end CriticalFK.P546
