import CriticalFK.P721Plan
import CriticalFK.P612InnerRotation
import CriticalFK.P612CircleCovariance

/-! The physical inner boundary measure does not depend on its root.
Consequently an atlas needs only one regular inner-chart witness. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P892
open S49 ST3 P626 P721

theorem inner_measure_eq {h : PField} {L : Loop}
    (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin)
    (h0 : S08.surroundsZero L) {p q : ℂ} {a b : ℂ → ℂ}
    (ha : RingChart 0 (inside L) (flat L.trace) p a)
    (hb : RingChart 0 (inside L) (flat L.trace) q b)
    (Ha : RegularLength (chg 2 pWin a h))
    (Hb : RegularLength (chg 2 pWin b h)) :
    (circleLen 2 (chg 2 pWin b h)).map b =
      (circleLen 2 (chg 2 pWin a h)).map a := by
  have hp : pole ∉ L.trace := by
    intro hp
    obtain ⟨z, -, hz⟩ := hsub hp
    exact OnePoint.coe_ne_infty z hz
  obtain ⟨c, hc, hab⟩ := P612.inner_chart_rotation hs hp h0 ha hb
  have hf := P612.inner_field_rotation (h := h) (p' := q)
    ha (disk_inside_subset hs hsub) hc hab
  have Hrot := Hb
  rw [hf] at Hrot
  have hm := P612.circle_rotation_push hc Ha.2.1 Hrot.2.1 Ha.2.2.2 Hrot.2.2.2
  rw [← hf] at hm
  have ma := P625.aem_supported P88.meas_circle Ha.2.2.2.1
    (ha.cont.mono subset_union_right)
  have mr : Measurable (fun z : ℂ => c * z) := by fun_prop
  have mae : AEMeasurable a ((circleLen 2 (chg 2 pWin b h)).map
      (fun z : ℂ => c * z)) := hm.symm ▸ ma
  calc
    _ = (circleLen 2 (chg 2 pWin b h)).map (a ∘ fun z => c * z) := by
      apply Measure.map_congr
      filter_upwards [ae_iff.2 Hb.2.2.2.1] with z hz
      exact hab (Or.inr hz)
    _ = ((circleLen 2 (chg 2 pWin b h)).map (fun z => c * z)).map a :=
      (AEMeasurable.map_map_of_aemeasurable mae mr.aemeasurable).symm
    _ = _ := by rw [hm]

/-- An atlas with a single, explicit regular inner chart witnessing the
nullness of its complement. -/
def WitnessAtlas (h : PField) (L : Loop) : Prop :=
  ∃ (A : ℕ → Set ℂ) (p : ℂ) (a : ℂ → ℂ),
    (∀ j, WeldArc h L (A j)) ∧
    RingChart 0 (inside L) (flat L.trace) p a ∧
    RegularLength (chg 2 pWin a h) ∧
    ((circleLen 2 (chg 2 pWin a h)).map a) (⋃ j, A j)ᶜ = 0

def HasRegularInner (h : PField) (L : Loop) : Prop :=
  ∃ (p : ℂ) (a : ℂ → ℂ), RingChart 0 (inside L) (flat L.trace) p a ∧
    RegularLength (chg 2 pWin a h)

theorem atlas_of_witness {h : PField} {L : Loop}
    (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin)
    (h0 : S08.surroundsZero L) (H : WitnessAtlas h L) : HasAtlas h L := by
  obtain ⟨A, p, a, hA, ha, Ha, hn⟩ := H
  refine ⟨A, hA, ?_⟩
  intro q b hb Hb
  rw [inner_measure_eq hs hsub h0 ha hb Ha Hb]
  exact hn

theorem atlas_iff_witness {h : PField} {L : Loop}
    (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin)
    (h0 : S08.surroundsZero L) :
    HasAtlas h L ↔ ¬ HasRegularInner h L ∨ WitnessAtlas h L := by
  constructor
  · intro H
    by_cases hr : HasRegularInner h L
    · obtain ⟨p, a, ha, Ha⟩ := hr
      obtain ⟨A, hA, hn⟩ := H
      exact Or.inr ⟨A, p, a, hA, ha, Ha, hn p a ha Ha⟩
    · exact Or.inl hr
  · rintro (hr | H)
    · refine ⟨fun _ => ∅, fun _ => Or.inl rfl, ?_⟩
      intro p a ha Ha
      exact (hr ⟨p, a, ha, Ha⟩).elim
    · exact atlas_of_witness hs hsub h0 H

end CriticalFK.P892

#print axioms CriticalFK.P892.inner_measure_eq
#print axioms CriticalFK.P892.atlas_iff_witness
