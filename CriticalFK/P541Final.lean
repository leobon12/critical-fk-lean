import CriticalFK.P556Exact

/-! P541: `ExactDensityBudgets`, `L8_2_rectangles`, `ExactConformalInput`. The charts of the exact maps converge to the prescribed
normalization (`P556.exact_converge`): L8.2 is used only for the maps of random size (ruling K37), their round readings pass to
exactly n edges by L7.27 and to the maps without central loop by `HasUnitCompanion`. Budgets and rectangle germs are read
off (P541Dens, P541Rect). -/
open CriticalFK CriticalFK.I01 MeasureTheory Filter

theorem CriticalFK.P541.L8_2_rectangles_of (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem)
    (hfam : CriticalFK.I01.SurfaceFamilyExists)
    (h27 : CriticalFK.I01.L7_27_actual) (h84 : CriticalFK.I01.C8_4b) (h82 : CriticalFK.I01.L8_2_similarity_actual)
    (hc : CriticalFK.I01.FieldCompanionExtension) (hm : CriticalFK.I01.ExactMarksOrientation) :
    CriticalFK.I01.L8_2_rectangles := fun Ω _ x T hT hx =>
  Eventually.of_forall (P541.rectangles_of_converge x T hx ((hm Ω x T hx).mono fun _ h => h.1)
    (P556.exact_converge t f hfam h27 h84 h82 hc hm hT hx))

theorem CriticalFK.P541.ExactDensityBudgets_of (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem)
    (hfam : CriticalFK.I01.SurfaceFamilyExists)
    (h27 : CriticalFK.I01.L7_27_actual) (h84 : CriticalFK.I01.C8_4b) (h82 : CriticalFK.I01.L8_2_similarity_actual)
    (hc : CriticalFK.I01.FieldCompanionExtension) (hm : CriticalFK.I01.ExactMarksOrientation) :
    CriticalFK.I01.ExactDensityBudgets := by
  intro Ω _ x T hT hx
  filter_upwards [P556.exact_converge t f hfam h27 h84 h82 hc hm hT hx, hm Ω x T hx] with ω h hi
  exact P541.densityBudgets_of_tendsto _ _ (P46.isMobius_symm _ (ST2.normalizingMap_spec hi.1).1) h

theorem CriticalFK.P541.ExactConformalInput_of (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem)
    (hfam : CriticalFK.I01.SurfaceFamilyExists)
    (h27 : CriticalFK.I01.L7_27_actual) (h84 : CriticalFK.I01.C8_4b) (h82 : CriticalFK.I01.L8_2_similarity_actual)
    (hc : CriticalFK.I01.FieldCompanionExtension) (hm : CriticalFK.I01.ExactMarksOrientation)
    (hr : CriticalFK.I01.ExactRectanglesConverge) : CriticalFK.I01.ExactConformalInput :=
  I01.ExactConformalInput_of I01.ExactChartBorel_of hm (P541.ExactDensityBudgets_of t f hfam h27 h84 h82 hc hm)
    (P541.L8_2_rectangles_of t f hfam h27 h84 h82 hc hm) hr

#print axioms CriticalFK.P541.L8_2_rectangles_of
#print axioms CriticalFK.P541.ExactDensityBudgets_of
#print axioms CriticalFK.P541.ExactConformalInput_of
