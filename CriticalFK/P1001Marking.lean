import CriticalFK.P1001Outline
import CriticalFK.P1001Charts

/-! Area marking is applied to the joint field/raw-loop law. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1001
open S49 ST3 P719

def areaTest (Φ : ℝ × Core → ℝ≥0∞) (x : Decor) : ℝ≥0∞ :=
  ∫⁻ z, markedTest Φ (x, z) ∂(P607.halfAM x.1 : Measure ℂ)

theorem measurable_areaTest {Φ : ℝ × Core → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable (areaTest Φ) :=
  P607.measurable_finite_integral (P607.measurable_halfAM.comp measurable_fst)
    (measurable_markedTest hΦ)

/-- Mark the already independent joint law with the area measure of its field. -/
theorem marked_raw {R : Reader} (hR : Reads R) {V : MDuo → Core}
    (hV : P888.ViewVersion R V) {Φ : ℝ × Core → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ p, Φ (total p.1.1, V p) ∂markedLaw =
      ∫⁻ h, ∫⁻ Γ, areaTest Φ (h, Γ) ∂rawLaw ∂S41.D2 := by
  let M : MDuo → ℝ≥0∞ := fun p => markedTest Φ ((p.1.1, R.disk p.1), p.2)
  have mM : Measurable M := (measurable_markedTest hΦ).comp
    ((measurable_fst.fst.prodMk (hR.meas.1.comp measurable_fst)).prodMk measurable_snd)
  rw [lintegral_congr_ae (markedTest_eq hR hV Φ), markedLaw,
    Measure.lintegral_bind P607.measurable_markKernel.aemeasurable mM.aemeasurable]
  have he : (fun x : S44.Duo => ∫⁻ p, M p ∂(S41.area 2 x.1).map (Prod.mk x))
      =ᵐ[S44.duoLaw] fun x => areaTest Φ (x.1, R.disk x) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae P291.area_fin] with x hx
    rw [lintegral_map mM measurable_prodMk_left]
    dsimp only [areaTest]
    rw [halfAM_eq hx.2]
  rw [lintegral_congr_ae he, ← lintegral_map (measurable_areaTest hΦ)
    (measurable_fst.prodMk hR.meas.1), raw_joint hR,
    lintegral_prod _ (measurable_areaTest hΦ).aemeasurable]

theorem areaTest_average {R : Reader} (hR : Reads R) (h0 : S41.D2 ≠ 0)
    {Φ : ℝ × Core → ℝ≥0∞} (hΦ : Measurable Φ) (h : HField) :
    ∫⁻ Γ, areaTest Φ (h, Γ) ∂rawLaw = fieldMean (loopMean Φ) h := by
  have mm : Measurable (fun p : LoopCollection × ℂ => markedTest Φ ((h, p.1), p.2)) :=
    (measurable_markedTest hΦ).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  simp only [areaTest]
  rw [lintegral_lintegral_swap mm.aemeasurable]
  change (∫⁻ z, ∫⁻ Γ, markedTest Φ ((h, Γ), z) ∂rawLaw ∂(P607.halfAM h : Measure ℂ)) =
    ∫⁻ z, ∫⁻ Γ, Φ (total h, (fieldView (h, z), Γ)) ∂nest
      ∂(P607.halfAM h : Measure ℂ)
  apply lintegral_congr_ae
  filter_upwards [P607.halfAM_inside h] with z hz
  dsimp only [markedTest, chartLoops]
  have mf : Measurable (fun Γ : LoopCollection => Φ (total h, (fieldView (h, z), Γ))) :=
    hΦ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [chart_eq hz, ← lintegral_map mf
    (mapCollection_continuous (P612.diskChart z hz)).measurable,
    chart_law hR h0 hz]

theorem marking_of : Marking := by
  intro R hR V hV Φ hΦ
  rw [marked_raw hR hV hΦ]
  by_cases h0 : S41.D2 = 0
  · simp [h0]
  · exact lintegral_congr fun h => areaTest_average hR h0 hΦ h

end CriticalFK.P1001
#print axioms CriticalFK.P1001.marking_of
