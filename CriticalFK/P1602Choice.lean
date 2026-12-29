import CriticalFK.P1602Gaps
import CriticalFK.P598Plan

/-! P1602: the choice of a chart for given pools follows from the pieces of P598 (its proof never uses which pools
were chosen). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1602
open I01 P598

theorem choiceFromKnows_of (h1 : I01.ChartsFromInput) (h2 : I01.FieldInputMeasurable) (g1 : P598.Gap1)
    (g2 : P598.Gap2) (g3 : P598.Gap3) (g6 : P598.Gap6) (g7 : P598.Gap7) (g8 : P598.Gap8) : ChoiceFromKnows := by
  intro Ω _ x T F L hb q hq K U hKc hKU hroom κ hj hK
  have hg : ReadChart.marks ≠ ReadChart.finite := by decide
  obtain ⟨p1,p2,p3,p4,p5⟩ := h2 .free Ω x hb.1 .marks hg
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.1
  have i4 := hj.1
  have i5 := (p5 U).1
  obtain ⟨W₀,hW₀,hKW,hWU,hWc⟩ := exists_open_between_and_isCompact_closure hKc U.isOpen hKU
  let W : Window := ⟨W₀,hW₀⟩
  have hin : Inside W U := ⟨hWc,hWU⟩
  obtain ⟨G,f,hr⟩ := reading_exists h1 hb hg hKc (points W)
  obtain ⟨S,hS,hS'⟩ := g3 Ω _ x T F L hb K U W hKc hKW hin G f hr
  refine chart_choice p2 p3 (averaged q κ) (g1 Ω _ x T F L hb) hr
    (kernel_ne_zero p2 p3 hr (g2 Ω _ x T F L hb K W hKc hKW hWc)) ?_
  exact finitelyMany_blocks (averaged q κ) hS hS'
    (g6 Ω _ x T F L hb q hq U hroom κ hj hK W hin)
    (g7 Ω _ x T F L hb q hq U hroom κ hj hK W hin)
    (g8 Ω _ x T F L hb q hq U hroom κ hj hK W hin)

theorem realization_of (g4 : P598.Gap4) : Realization :=
  fun Ω _ x T F L hb => g4 Ω _ x T F L hb

end CriticalFK.P1602
#print axioms CriticalFK.P1602.choiceFromKnows_of
