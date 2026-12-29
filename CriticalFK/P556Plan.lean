import CriticalFK.P556Convert
import CriticalFK.P589Profiles
import CriticalFK.P1602Frame

/-! P556: L8.2 for the pinned maps of random size from three pieces and earlier
steps. Route: in the chart `marks` the reading at almost every point is a function of the input (products, variance); two
inputs which share a disk around the point give the same value (Gap2); a zero-one law (Gap1) makes it a number; the
conversion of p. 139 with ratio 1 makes it one number for all points and directions; Gap3 leads to the chart `sphere`, through
the event "third mark red" (`P1602.to_sphere`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P556
open I01

/-- Zero-one law at almost every fixed point z (p. 145), text `P556.GermZeroOne` in `P556Const.lean`: an event A of the
embedded input which does not change (off a null set S) between two inputs with a common whole positive disk around z has
mass 0 or 1. Idea: almost surely there are infinitely many nested noncentral positive callers a_1, a_2, .. around z. (1) Given
the contents of the disk of a_n (`P598.SameChild`: mode, tree below, places) take two conditionally independent completions; both lie
in S and share the disk, so 1_A is a function of the contents of a_n for each n. (2) Given both fields and all walls the sources in the
rings between a_n and a_(n+1) are independent (S09.P5_16, S10.P6_1, fresh sources), so by Kolmogorov 1_A is a function of the
fields, and by (1) of the fields near z. (3) The germ of the field pair is trivial: `P555.Gap5` (`P923.Gap5_of`) and the
comparison `P555.Gap6`, `P555.Gap7`, `P555.LocalDomination`; class of the fields in the chart `marks`: `P545.Carrier.nu_class`,
`P701.fieldsLaw_class`. The chart `marks` matters: the three marks are drawn by the maps, not by the embedding.
Standard Borel: work on the law of `surfaceInput x`, not on Ω. -/
def Gap1 : Prop := GermZeroOne

/-- See the comment in `P1432Plan.lean`. -/
def Gap2 : Prop := P1432.Gap2

/-- Word for word `P557.FrameKernels` = `P557.Gap7`: one kernel of the view gives the conditional law of all profiles given the
embedded input, in the chart `sphere` and, on the event "third mark red", in the chart `marks`. -/
def Gap3 : Prop := P557.FrameKernels

/-- **L8.2 from three pieces.** -/
theorem L8_2_similarity_actual_plan (h1 : CriticalFK.P556.Gap1) (h2 : CriticalFK.P556.Gap2) (h3 : CriticalFK.P556.Gap3)
    (hb : CriticalFK.I01.SurfaceBlockExtractionExists) (hr : CriticalFK.I01.L7_20_readout_actual)
    (hk : CriticalFK.I01.L7_20_kernels_actual) (hp : CriticalFK.I01.L7_20_product_actual)
    (hc : CriticalFK.I01.ChartsFromInput) (hU : CriticalFK.I01.U8_2_conversion_actual)
    (hf : CriticalFK.I01.FieldCompanionExtension) (h9 : CriticalFK.S08.P5_9) : CriticalFK.I01.L8_2_similarity_actual := by
  intro Ω _ x hx he T hT hl Φ hΦ hB hloc
  obtain ⟨c, h⟩ := one_value h1 h2 hb hr hk hp hc hU (P589.FieldInputMeasurable_of hf) hx hT hl hΦ hB hloc
  refine ⟨c, fun a ha => (h a ha).mono fun z hz => ?_⟩
  obtain ⟨G, hG, e⟩ := germ_read (rawGermLaw x) T hloc one_pos
  let E : Set SurfaceProfiles := {v | G (movedProfiles z a⁻¹ (Metric.closedBall 0 1) v) = c}
  have hE : MeasurableSet E := (hG.comp (P701.movedProfiles_measurable _ _ _)) (measurableSet_singleton c)
  have hs : ∀ᵐ ω ∂x.primary.law, surfaceProfiles .sphere x T ω ∈ E :=
    P1602.to_sphere h3 h9 (x := x) hx hT hl he.2.1 hE (hz.mono fun ω hω _ =>
      (e .marks Ω x ω _ (fun _ _ => rfl) a z ha).symm.trans hω)
  have hF : MeasurableSet {s : GermSample PalmSample | Φ (regauge (recentering a z) s) = c} :=
    (hΦ.comp ((P555.GaugeMeasurable_of PalmSample).comp (measurable_id.prodMk measurable_const)))
      (measurableSet_singleton c)
  refine ae_rawGermLaw hf x hx hF (hs.mono fun ω hω w => ?_)
  refine (e .sphere Ω x ω (P543.sampleOf x ω w) (fun j p => ?_) a z ha).trans hω
  simp [P543.sampleOf, chartAt, P589.forwardStage, gaugeMap]

end CriticalFK.P556

#print axioms CriticalFK.P556.L8_2_similarity_actual_plan
