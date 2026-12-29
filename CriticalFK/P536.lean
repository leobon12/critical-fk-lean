import CriticalFK.P536Events
import CriticalFK.I01StatementsChartCompiler

/-! P536: the chart code and the support of the compiled charts are Borel events. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P536
open I01 P564

/-- One interface of a piece. -/
def port {x : PalmSample} (q : BoundaryPort) (z : MosaicPiece x) : List (ℕ × ℕ) :=
  ((if q.2.1 then z.outputs else z.inputs)[q.2.2]?).getD []

theorem port_toBase (q : BoundaryPort) (x : PalmSample) (z : MosaicPiece x) :
    port q (toBase x z) = port q z :=
  congrArg₂ (fun a c : List (List (ℕ × ℕ)) => ((if q.2.1 then a else c)[q.2.2]?).getD [])
    (outputs_toBase x z) (inputs_toBase x z)

def codePort (q : BoundaryPort) (d : Code) : List (ℕ × ℕ) :=
  ((d.2.2.2[q.1]?).map (port q)).getD []

theorem interface_eq (P : ℝ) (h : ℕ) (x : PalmSample) (m : MosaicMarks) (q : BoundaryPort) :
    chartInterface x P h m q = codePort q (codeOf P h x m) := by
  have he : (codeOf P h x m).2.2.2[q.1]? = ((finiteMosaicPieces x P h m)[q.1]?).map (toBase x) :=
    List.getElem?_map
  unfold codePort chartInterface
  rw [he]
  cases (finiteMosaicPieces x P h m)[q.1]? with
  | none => rfl
  | some z => exact (port_toBase q x z).symm

/-- The chart code reads the pieces, the mark keys and the groups. -/
theorem chartCode_congr {x y : PalmSample} {P : ℝ} {h : ℕ} {m n : MosaicMarks}
    {G : List (List ℕ)} (hc : codeOf P h x m = codeOf P h y n)
    (hk : chartMarkKeys x h = chartMarkKeys y h) :
    finiteChartCode x P h m G = finiteChartCode y P h n G := by
  have hi : chartInterface x P h m = chartInterface y P h n := by
    funext q
    rw [interface_eq, interface_eq, hc]
  unfold finiteChartCode transportRows chartKey
  simp only [hi, hk]

section Events
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
  (hf : ∀ j, Measurable (p.finite j)) (hc : HasMeasurableCharts p)
  {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (hb : b.Separated)
include hf hc hb

theorem chartCode_measurable (h j : ℕ) (c : FiniteChartCode) :
    MeasurableSet {z : Ω × MosaicMarks | retainedChartCode p b j z.1 h z.2 = c} := by
  refine measurableSet_setOfPred.2 (measurable_fibres _
    ((codeAt_measurable p j h (hf j)).prodMk
      (((chartKeys_measurable h).comp ((hf j).comp measurable_fst)).prodMk
        (owners_measurable p j h (hf j) (hc j).1 b hb))) fun z z' he => ?_)
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  obtain ⟨h2,h3⟩ := Prod.mk.inj h2
  unfold retainedChartCode
  rw [groups_congr p j h b h3, chartCode_congr h1 h2]

theorem retainedChart_measurable (c : FiniteChartCode) :
    MeasurableSet {z : Ω × MosaicMarks | RetainedChart p b c z} := by
  set h := c.key.requests
  have hcell := Hits.upper fun j => cell_hits p j h (hf j) (hc j).1
  have hstar := Hits.upper fun j => star_hits p j h (hf j) (hc j).1
  have hH := hcell.union hstar
  simp only [RetainedChart, ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact complete_measurable b hb hH (fun z => limitRetention p b z.1 h z.2)
      (fun _ _ => rfl) (fun _ _ => rfl)
  · simp only [ofPred_forall]
    refine MeasurableSet.iInter fun a => cover_measurable b hb hH
      (fun i z => (upper_closed _).union (upper_closed _)) (mosaicRequests h).length
      (fun i z hi => ?_) (fun z => limitRetention p b z.1 h z.2) (fun _ _ => rfl)
      (fun _ _ => rfl) a
    simp only [cell_none p _ h hi, star_none p _ h hi, upper_empty, union_empty]
  · simp only [eventually_atTop, ofPred_exists, ofPred_forall]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (finiteComplete_measurable p j h (hf j) (hc j).1 b hb).inter
        ((covered_measurable p j h (hf j) (hc j).1 b hb).inter
          (groups_measurable p j h (hf j) (hc j).1 b hb c.groups))

end Events

theorem ChartCodeMeasurable_of : CriticalFK.I01.ChartCodeMeasurable := by
  intro Ω _ x hx B b hb h j c
  exact (chartCode_measurable x.primary (fun j => (hx.1.1.1.2.1 j).2.1) hx.2.1 b hb h j
    c).nullMeasurableSet

theorem RetainedChartMeasurable_of : CriticalFK.I01.RetainedChartMeasurable := by
  intro Ω _ p hp hc B b hb c
  exact (retainedChart_measurable p (fun j => (hp.1.2.1 j).2.1) hc b hb c).nullMeasurableSet

#print axioms ChartCodeMeasurable_of
#print axioms RetainedChartMeasurable_of
end CriticalFK.P536
