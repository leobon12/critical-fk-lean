import CriticalFK.P626InverseField

/-! The symmetry argument for actual loop charts. These implications do not
assume or use a cut law, an inside/outside product law, or preservation of depth. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P626
open S49 ST3 Lib.SphereTopology

theorem ae_outer_property_of_inner (hM : S43.WholePlaneMobius)
    {ν : ProbabilityMeasure LoopCollection} (hν : S43.IsWholePlaneNestedCLE4 ν)
    {P : PField → Prop}
    (hi : ∀ᵐ x ∂referenceField.prod (ν : Measure LoopCollection),
      ∀ i : Occurrence x.2, (occurrenceLoop i).IsSimple → pole ∉ (occurrenceLoop i).trace →
        S08.surroundsZero (occurrenceLoop i) → ∀ (p : ℂ) (b : ℂ → ℂ),
          RingChart 0 (inside (occurrenceLoop i)) (flat (occurrenceLoop i).trace) p b →
            P (chg 2 pWin b x.1)) :
    ∀ᵐ x ∂referenceField.prod (ν : Measure LoopCollection),
      ∀ i : Occurrence x.2, (occurrenceLoop i).IsSimple → pole ∉ (occurrenceLoop i).trace →
        S08.surroundsZero (occurrenceLoop i) → ∀ (p : ℂ) (a : ℂ → ℂ),
          RingChart 0 (outside deletedPlane (occurrenceLoop i)) (flat (occurrenceLoop i).trace) p a →
            P (chg 2 pWin a x.1) := by
  have hi' := (inversePair_preserving hM hν).quasiMeasurePreserving.ae hi
  filter_upwards [hi'] with x hx
  intro i hs hp h0 p a ha
  obtain ⟨e, he⟩ := mapCollection_spec invertHomeo x.2
  have hx' := hx (e i)
  change ∀ (_ : (occurrenceLoop (e i)).IsSimple)
    (_ : pole ∉ (occurrenceLoop (e i)).trace)
    (_ : S08.surroundsZero (occurrenceLoop (e i))) (p : ℂ) (b : ℂ → ℂ),
    RingChart 0 (inside (occurrenceLoop (e i))) (flat (occurrenceLoop (e i)).trace) p b →
      P (chg 2 pWin b (inverseField x.1)) at hx'
  rw [he i] at hx'
  have hh := hx' (inverseLoop_simple hs) (inverseLoop_pole h0)
    (inverseLoop_around hs hp h0) p⁻¹ (fun z => (a z)⁻¹)
    (inverse_outer_chart hs hp h0 ha)
  rwa [inverse_outer_field ha] at hh

theorem ae_perim_eq_of_domination (hM : S43.WholePlaneMobius)
    {ν : ProbabilityMeasure LoopCollection} (hν : S43.IsWholePlaneNestedCLE4 ν)
    (hdom : ∀ᵐ x ∂referenceField.prod (ν : Measure LoopCollection),
      ∀ i : Occurrence x.2, (occurrenceLoop i).IsSimple → pole ∉ (occurrenceLoop i).trace →
        S08.surroundsZero (occurrenceLoop i) → ∀ (p : ℂ) (a b : ℂ → ℂ),
          RingChart 0 (outside deletedPlane (occurrenceLoop i)) (flat (occurrenceLoop i).trace) p a →
          RingChart 0 (inside (occurrenceLoop i)) (flat (occurrenceLoop i).trace) p b →
            perim 2 (chg 2 pWin b x.1) ≤ perim 2 (chg 2 pWin a x.1)) :
    ∀ᵐ x ∂referenceField.prod (ν : Measure LoopCollection),
      ∀ i : Occurrence x.2, (occurrenceLoop i).IsSimple → pole ∉ (occurrenceLoop i).trace →
        S08.surroundsZero (occurrenceLoop i) → ∀ (p : ℂ) (a b : ℂ → ℂ),
          RingChart 0 (outside deletedPlane (occurrenceLoop i)) (flat (occurrenceLoop i).trace) p a →
          RingChart 0 (inside (occurrenceLoop i)) (flat (occurrenceLoop i).trace) p b →
            perim 2 (chg 2 pWin b x.1) = perim 2 (chg 2 pWin a x.1) := by
  have hd' := (inversePair_preserving hM hν).quasiMeasurePreserving.ae hdom
  filter_upwards [hdom, hd'] with x hx hTx
  intro i hs hp h0 p a b ha hb
  apply le_antisymm (hx i hs hp h0 p a b ha hb)
  obtain ⟨e, he⟩ := mapCollection_spec invertHomeo x.2
  have ht := hTx (e i)
  change ∀ (_ : (occurrenceLoop (e i)).IsSimple)
    (_ : pole ∉ (occurrenceLoop (e i)).trace)
    (_ : S08.surroundsZero (occurrenceLoop (e i))) (p : ℂ) (a b : ℂ → ℂ),
      RingChart 0 (outside deletedPlane (occurrenceLoop (e i))) (flat (occurrenceLoop (e i)).trace) p a →
      RingChart 0 (inside (occurrenceLoop (e i))) (flat (occurrenceLoop (e i)).trace) p b →
      perim 2 (chg 2 pWin b (inverseField x.1)) ≤ perim 2 (chg 2 pWin a (inverseField x.1)) at ht
  rw [he i] at ht
  have hh := ht (inverseLoop_simple hs) (inverseLoop_pole h0)
    (inverseLoop_around hs hp h0) p⁻¹ (fun z => (b z)⁻¹) (fun z => (a z)⁻¹)
    (inverse_inner_chart hs hp h0 hb) (inverse_outer_chart hs hp h0 ha)
  rwa [inverse_inner_field hb, inverse_outer_field ha] at hh

end CriticalFK.P626

#print axioms CriticalFK.P626.ae_outer_property_of_inner
#print axioms CriticalFK.P626.ae_perim_eq_of_domination
