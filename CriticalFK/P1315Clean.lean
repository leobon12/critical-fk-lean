import CriticalFK.P1315Main
import CriticalFK.P1315Ziemer
import CriticalFK.P547Uniformization

/-! P1315: the text of `P552.Gap5` with the total definition `ST4.uniformization` written out.
The coordinate change here and the one of `I01.ChartRealization` are equal (`coordinate_eq`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1315

/-- `I01.ChartRealization.coordinate` with `ST4.uniformization`. -/
def cleanCoordinate (r : I01.ChartRealization) : ST1.Sphere ≃ₜ ST1.Sphere :=
  if h : ∃ f : ST1.Sphere ≃ₜ ST1.Sphere, ∀ z, f z = ST4.uniformization
      (ST1.representative r.sample.2.1.1.1).1 r.sample.2.1.1.2 (r.placement.symm z)
  then h.choose else Homeomorph.refl _

theorem cleanCoordinates : Coordinates cleanCoordinate := by
  intro r
  have hN : ST1.IsNormalized (mp r).1.val r.sample.2.1.1.2
      (ST4.uniformization (mp r).1 r.sample.2.1.1.2) :=
    ST4.uniformization_spec_of P266.uniformizationExists _ _
  obtain ⟨u, hu⟩ := hN.1.1
  refine ⟨u, by rw [hu]; exact hN.1, fun y => ?_⟩
  have h : ∃ f : ST1.Sphere ≃ₜ ST1.Sphere, ∀ z, f z = ST4.uniformization
      (ST1.representative r.sample.2.1.1.1).1 r.sample.2.1.1.2 (r.placement.symm z) :=
    ⟨r.placement.symm.trans u, fun z => congrFun hu _⟩
  have hc : ∀ z, cleanCoordinate r z = u (r.placement.symm z) := by
    intro z
    unfold cleanCoordinate
    rw [dite_eq_left h, h.choose_spec z, ← hu]
  rw [Homeomorph.symm_apply_eq, hc, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]

/-- `P552.Gap5` for the total uniformization. -/
theorem Gap5_clean : Gap5For cleanCoordinate :=
  Gap5For_of (P535.extremalLength_iUnion Gap1_of Gap2_of Gap3_of) cleanCoordinates

/-- The replacement does not change the meaning. -/
theorem coordinate_eq : I01.ChartRealization.coordinate = cleanCoordinate := by
  rfl

#print axioms Gap5For
#print axioms cleanCoordinate
#print axioms Gap5For_of
#print axioms Gap5_clean
#print axioms coordinate_eq
#print axioms P552.Gap5
end CriticalFK.P1315
