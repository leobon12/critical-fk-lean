import CriticalFK.P1833Law

/-! P1833: the construction has the proposed clause: the input law of an extraction before its marks (`P1637.Bare`) has free marks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1833
open I01 P1704 P1637

/-- Marks which are free given the tree make the input law keep its value when they are drawn again. -/
theorem freeMarks_of_given {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : Ω → S12.PrimaryInput}
    (hn : Measurable n) {E : Ω → EmbeddedPart} (hE : AEMeasurable E μ) (h : FreeMarksGiven μ n E) :
    FreeMarks (μ.map fun ω => (n ω,E ω)) := by
  obtain ⟨T,hT,hl,-⟩ := transport (Measure.dirac ()) (measurable_const (a := Measure.dirac (Classical.arbitrary ST1.Sphere)))
    fun _ => inferInstance
  have hst : Measurable fun v : SurfaceInput => v.2.1.1.1.1.1 := by fun_prop
  have hj : Measurable fun w : SurfaceInput × Triple => withMarks w.1 w.2 := by unfold withMarks; fun_prop
  have h1 := redrawn hT hl μ (hn.aemeasurable.prodMk hE) hst hj
  have h2 := law_new μ hn hE hT hl h
  exact (congrArg (Measure.bind (μ.map fun ω => (n ω,E ω))) (funext fun v => (draw_eq hst hj v).symm)).trans (h1.symm.trans h2)

theorem free_of_bare {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : Bare x) : FreeMarks (inputLaw x) := by
  have hp : IsProbabilityMeasure x.primary.law := hx.primary.2.2.1.1
  have hn : Measurable fun ω => (x.primary.limit ω).tree := (P538.neutralPast_measurable x hx.primary).fst
  exact freeMarks_of_given hn (embedded_aemeasurable hx) fun C A B hC hA hB => hx.marks (Prod.fst ⁻¹' C) A B (measurable_fst hC) hA hB

end CriticalFK.P1833
#print axioms CriticalFK.P1833.free_of_bare
