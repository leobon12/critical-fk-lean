import CriticalFK.P1065Plan
import CriticalFK.P1210Indep
import CriticalFK.P1210Base

/-! P1065.Gap6: conditioning a meeting on its base record. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1210
open S10 P801 P1018 P1065 IGBlueprint.Lib.N22_1Fin

/-- Joins of countably generated sigma-algebras. -/
theorem generated_sup {Ω : Type} {m m' : MeasurableSpace Ω}
    (h : @MeasurableSpace.CountablyGenerated Ω m) (h' : @MeasurableSpace.CountablyGenerated Ω m') :
    @MeasurableSpace.CountablyGenerated Ω (m ⊔ m') :=
  @MeasurableSpace.CountablyGenerated.sup Ω m m' h h'

/-- **Freezing**: a fibre over the base record is a meeting with a trivial base record. -/
theorem Gap6_of : P1065.Gap6 := by
  intro d P
  by_cases hB : IsBase d P
  swap
  · intro ℛ g v H
    exact absurd H.isBase hB
  have := hB.probability
  obtain ⟨κ, hκ, f1, aU⟩ := base_fibre d hB
  have pae := hκ.ae
  have ppos := hκ.positive
  have pfr := hκ.frozen
  have cK : @MeasurableSpace.CountablyGenerated d.Ω (MeasurableSpace.comap d.K inferInstance) :=
    MeasurableSpace.CountablyGenerated.comap d.K
  have cG := generated_sup cK hB.base_generated
  have lG := sup_le hB.full_base.hm.comap_le hB.full_base.le
  have lC := hB.full_child.le
  intro ℛ g v H HB N hN hpos
  have f3 := record_fibre d.base ℛ (mΩ := d.mΩ) hκ H.base_le H.generated H.full
    (aU.mono fun _ h _ => h.mono inf_le_left)
  have f4 := condIndep_fibre d.base (MeasurableSpace.comap d.K inferInstance ⊔ d.base) d.child ℛ
    (mΩ := d.mΩ) hκ le_sup_right lG lC (FullRecordOn.le (mΩ := d.mΩ) H.full) cG hB.child_generated
    H.generated
    H.independent
  have key : ∀ᵐ x ∂P, IsMeeting d (κ x) ℛ g v ∧ MeetingBounds d (κ x) g v ∧ Frozen d (κ x) := by
    filter_upwards [f1, f3, f4, pae _ H.valid, pae _ H.mean, pae _ HB, pfr]
      with x f1 f3 f4 f8 f9 f10 f11
    exact ⟨⟨f1, H.base_le, H.generated, H.measurable_other, H.measurable_shifts, f3,
      H.failure, f8, f9, f4⟩, f10, f11⟩
  obtain ⟨x, ⟨h1, h2, h3⟩, hx⟩ := ppos N hN hpos _ key
  exact ⟨κ x, h1, h2, h3, hx⟩

#print axioms Gap6_of

end CriticalFK.P1210
