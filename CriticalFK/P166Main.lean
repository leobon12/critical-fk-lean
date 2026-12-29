import CriticalFK.P166FieldTree
import CriticalFK.S07RepairP156
import CriticalFK.S08StatementsRoutes
import CriticalFK.S08StatementsAdapters
import CriticalFK.S08StatementsPeeling

/-! **P166**: finite and countable target families, and Proposition 5.11. -/
noncomputable section
open MeasureTheory Set
namespace CriticalFK.P166

/-- Compatibility name for the strengthened critical construction. -/
abbrev P5_7_repaired := S07.P5_7_repaired

/-- A finite projection of the launches of one protocol. -/
lemma measurable_launches (m : ℕ) :
    Measurable fun (F : S07.LaunchFamily) (i : Fin m) => F i :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem routes_consistent (hL : S04.L4_4_limit) (h : S07.P5_7) : S08.CountableRouteConsistency := by
  intro z hz
  have := signed_prob hL hz 0
  refine ⟨fun R hR => ?_, fun u hu => (h.1 z hz 0).fixed_list u hu⟩
  have hm := ((h.1 z hz 0).1 R hR.1).1
  refine ⟨?_, fun k => ?_⟩
  · unfold S07.continuationLaw
    exact (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  · rw [Measure.map_map (Measurable.of_eval fun _ => measurable_pi_apply _) (measurable_launches _)]
    rfl

/-- U5.11-projective. -/
theorem U5_11_projective_of (h1 : CriticalFK.S04.L4_4_limit) (h2 : CriticalFK.S07.P5_7_repaired) :
    CriticalFK.S08.U5_11_projective := ⟨routes_consistent h1 h2, projectiveCoupling⟩

/-- U5.11-finite-induction, from P5.7 with the law after separation. -/
theorem U5_11_finite_induction_of (h1 : CriticalFK.S04.L4_4_limit) (h2 : CriticalFK.S07.L5_1)
    (h3 : CriticalFK.S08.L5_10) (h4 : CriticalFK.S08.L5_10b) (h5 : CriticalFK.S07.P5_7_repaired) :
    CriticalFK.S08.U5_11_finite_induction := by
  have hp := fun b => (h4.2.2.1 b).1
  have hSF : SameField := sameField_of h2 h5.1 h1 fun z hz => (h5.1 z hz 0).2.2.2.2.2
  have hM : FieldMeasurable := fieldMeasurable_of h5.1 h1
  exact ⟨twoTargets h2 hSF hM hp h3.2.1, finiteRoute h2 hp h3.2.1 hSF, finiteTree h2 hp h3.2.1 hSF,
    fun z hz a u h0 h1 => two_field h2 hSF hM hz h0 h1, hSF⟩

/-- U5.11-countable. -/
theorem U5_11_countable_of (h1 : CriticalFK.S04.L4_4_limit) (h2 : CriticalFK.S07.L5_1)
    (h3 : CriticalFK.S08.L5_10) (h4 : CriticalFK.S08.L5_10b) (h5 : CriticalFK.S07.P5_7_repaired)
    (h6 : CriticalFK.S08.U5_11_finite_induction) : CriticalFK.S08.U5_11_countable := by
  have hp := fun b => (h4.2.2.1 b).1
  have hSF : SameField := h6.2.2.2.2
  exact ⟨countableTargets h2 hSF (fieldMeasurable_of h5.1 h1) hp h3.2.1,
    countableFresh h2 hp h3.2.1 hSF⟩

/-- **P5.11.** -/
theorem P5_11_of (h1 : CriticalFK.S04.L4_4_limit) (h2 : CriticalFK.S07.L5_1)
    (h3 : CriticalFK.S08.L5_10) (h4 : CriticalFK.S08.L5_10b) (h5 : CriticalFK.S07.P5_7_repaired)
    (h6 : CriticalFK.S08.U5_11_finite_induction) : CriticalFK.S08.P5_11 :=
  ⟨h6.2.1, h6.2.2.1, routes_consistent h1 h5, h6.2.2.2.2, projectiveCoupling,
    U5_11_countable_of h1 h2 h3 h4 h5 h6⟩

/-- P5.11 without the intermediate statement. -/
theorem P5_11_of_repaired (h1 : CriticalFK.S04.L4_4_limit) (h2 : CriticalFK.S07.L5_1)
    (h3 : CriticalFK.S08.L5_10) (h4 : CriticalFK.S08.L5_10b) (h5 : CriticalFK.S07.P5_7_repaired) :
    CriticalFK.S08.P5_11 :=
  P5_11_of h1 h2 h3 h4 h5 (U5_11_finite_induction_of h1 h2 h3 h4 h5)

end CriticalFK.P166

#print axioms CriticalFK.P166.U5_11_projective_of
#print axioms CriticalFK.P166.U5_11_finite_induction_of
#print axioms CriticalFK.P166.U5_11_countable_of
#print axioms CriticalFK.P166.P5_11_of
#print axioms CriticalFK.P166.P5_11_of_repaired
