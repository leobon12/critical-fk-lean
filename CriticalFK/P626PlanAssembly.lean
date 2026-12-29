import CriticalFK.P626PlanDefs

/-! The completed symmetry/contact step. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P626
open S49 ST3

theorem chart_measure_total {r : ℝ} {U K : Set ℂ} {p : ℂ} {a : ℂ → ℂ}
    (ha : RingChart r U K p a) {s : ℝ} (h : Fld (ringWin s)) :
    (circleLen 2 h).map a univ = perim 2 h := by
  have hm := P625.aem_supported P88.meas_circle (P625.length_supported h)
    (ha.cont.mono subset_union_right)
  rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, preimage_univ]
  rfl

theorem plane_equal_of_contacts (hM : S43.WholePlaneMobius)
    (hν : S43.IsWholePlaneNestedCLE4 wholeP)
    (hi : PlaneAE InnerRegular) (ho : PlaneAE PlaneOuterRegular)
    (hc : PlaneAE PlaneContacts) : PlaneAE PlaneLengthsEqual := by
  have hd : ∀ᵐ x ∂referenceField.prod whole,
      ∀ i : Occurrence x.2, (occurrenceLoop i).IsSimple →
        pole ∉ (occurrenceLoop i).trace → S08.surroundsZero (occurrenceLoop i) →
        ∀ (p : ℂ) (a b : ℂ → ℂ),
          RingChart 0 (outside deletedPlane (occurrenceLoop i))
            (flat (occurrenceLoop i).trace) p a →
          RingChart 0 (inside (occurrenceLoop i)) (flat (occurrenceLoop i).trace) p b →
          perim 2 (chg 2 pWin b x.1) ≤ perim 2 (chg 2 pWin a x.1) := by
    filter_upwards [hi, ho, hc] with x hix hox hcx
    intro i hs hp h0 p a b ha hb
    obtain ⟨C, hC, he⟩ := hcx i hs hp h0 p a b ha hb
      (hix i hs hp h0 p b hb) (hox i hs hp h0 p a ha).1
    have hd := le_of_agree_off_contact hC he univ
    simpa only [chart_measure_total hb, chart_measure_total ha] using hd
  have he := ae_perim_eq_of_domination hM hν hd
  filter_upwards [hi, ho, hc, he] with x hix hox hcx hex
  intro i hs hp h0 p a b ha hb
  obtain ⟨C, hC, he⟩ := hcx i hs hp h0 p a b ha hb
    (hix i hs hp h0 p b hb) (hox i hs hp h0 p a ha).1
  haveI : IsFiniteMeasure (circleLen 2 (chg 2 pWin b x.1)) :=
    P91.CircleLength.finite (hix i hs hp h0 p b hb).2.2.2
  have ht : (circleLen 2 (chg 2 pWin b x.1)).map b univ =
      (circleLen 2 (chg 2 pWin a x.1)).map a univ := by
    rw [chart_measure_total hb, chart_measure_total ha]
    exact hex i hs hp h0 p a b ha hb
  exact (eq_of_agree_off_contact hC he ht).1

end CriticalFK.P626

#print axioms CriticalFK.P626.plane_equal_of_contacts
