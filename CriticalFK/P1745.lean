import CriticalFK.P546Plan
import CriticalFK.P1451Law

/-! P1745: `P546.Gap3`, the class of the local fields of an ordinary extraction in a disk off the marks 0 and 1
(pp. 18, 139). The law of the two fields is absolutely continuous to the critical sphere with an independent Gaussian
height and an independent auxiliary field (`P1451.painted_reference`); in a window without marks this pair is
absolutely continuous to the gauge prototype (`P1604.window_ac`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1745
open I01

/-- The upper half of `P1451.ordinary_class`; it does not need that both colourings occur. -/
theorem fields_ac (h : S02.CLE4SphereLaw) (hU : S10.U6_1b) {Ω : Type} [MeasurableSpace Ω]
    {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) :
    (ordinaryFieldLaw x).map (ordinaryFields x) ≪ P1604.real.prod S10.auxiliaryLaw := by
  have : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of h hU).1
  have : IsProbabilityMeasure x.law := hx.2.1
  have hj : Measurable fun ω => (x.limit ω,x.height ω) := hx.2.2.2.1.prodMk hx.2.2.2.2.1
  have e : (ordinaryFieldLaw x).map (ordinaryFields x) =
      P705.paintedFields (x.law.map fun ω => (x.limit ω,x.height ω)) := by
    rw [P705.ordinaryFieldLaw_painted x hx.2.2.2.1, P705.paintedFields,
      ← P705.push_compProd (κ := (P705.paintedKernel .marks).comap Prod.fst measurable_fst) hj,
      Measure.map_map P705.paintedRead_measurable (hj.prodMap measurable_id)]
    congr 1
  rw [e, ← P1604.real_eq, ← P701.realLaw_free]
  exact P1451.painted_reference h hU hx.2.2.2.2.2.1

/-- A closed disk in the prototype chart contains no mark. -/
theorem disk_markFree {c : ℂ} {ρ : ℝ} (hc : Metric.closedBall c ρ ⊆ (prototypeChart.1 : Set ℂ)) :
    MarkFree (closure (Metric.ball c ρ)) := by
  have hs : closure (Metric.ball c ρ) ⊆ ({0, 1} : Set ℂ)ᶜ :=
    (Metric.closure_ball_subset_closedBall.trans hc).trans interior_subset
  exact ⟨(isCompact_closedBall c ρ).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall,
    fun h0 => hs h0 (by simp), fun h1 => hs h1 (by simp)⟩

/-- **`P546.Gap3`.** -/
theorem Gap3_of (h : CriticalFK.S02.CLE4SphereLaw) (hU : CriticalFK.S10.U6_1b) : CriticalFK.P546.Gap3 := by
  intro Ω _ x hx c ρ hc
  obtain ⟨R, hR⟩ := (isCompact_closedBall c ρ).isBounded.subset_ball 0
  refine ⟨R, hR, ?_⟩
  have mF := P513.measurable_ordinaryFields x hx.2.2.2.1 hx.2.2.2.2.1
  have mW := P589.localFields_measurable ⟨Metric.ball c ρ, Metric.isOpen_ball⟩
  have h1 := ((fields_ac h hU hx).map mW).trans
    (P1604.window_ac (disk_markFree hc) (Metric.closure_ball_subset_closedBall.trans hR))
  rwa [Measure.map_map mW mF] at h1

end CriticalFK.P1745
#print axioms CriticalFK.P1745.Gap3_of
