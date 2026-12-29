import CriticalFK.P601Chart

/-! P601: measurable observables and the length and mass of the marked disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P601
open S04 S49 P88
attribute [local irreducible] chg P607.centered P607.pointField

theorem measurable_mass : Measurable (mass 2 : PField → ℝ≥0∞) := by
  unfold S49.mass S41.area
  simp only [ite_true]
  exact (Measure.measurable_coe MeasurableSet.univ).comp (P47.measurable_criticalChaos pWin)

theorem measurable_circleLen : Measurable (circleLen 2 : PField → Measure ℂ) := by
  unfold S49.circleLen S04.boundaryInitial
  simp only [ite_true]
  change Measurable fun h : PField => ENNReal.ofReal (boundaryScale 2) •
    (boundaryCritical (slab 0) P603.Jc (chg 2 (slab 0) P603.E h)).map
      (fun x : ℝ => P603.E x)
  exact P101.measurable_smul ((Measure.measurable_map _
    (P603.continuous_E.comp Complex.continuous_ofReal).measurable).comp
      ((P101.measurable_boundaryCritical (P625.flat_slab zero_lt_one)).comp
        (measurable_chg 2 (P625.conf_angle 0)))) _

theorem measurable_circleLength (l : ℝ) :
    MeasurableSet {h : PField | CircleLength (circleLen 2 h) l} := by
  have he : {h : PField | CircleLength (circleLen 2 h) l} =
      {h | circleLen 2 h univ < ⊤} ∩
      {h | CircleLength (finiteVersion (circleLen 2 h)) l} := by
    ext h
    change CircleLength (circleLen 2 h) l ↔
      circleLen 2 h univ < ⊤ ∧ CircleLength (finiteVersion (circleLen 2 h)) l
    constructor
    · intro H
      haveI := P91.CircleLength.finite H
      exact ⟨measure_lt_top _ _, by simpa only [P91.finiteVersion_coe] using H⟩
    · rintro ⟨hfin, H⟩
      haveI : IsFiniteMeasure (circleLen 2 h) := ⟨hfin⟩
      simpa only [P91.finiteVersion_coe] using H
  rw [he]
  exact (measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp
    measurable_circleLen) measurable_const).inter
      ((P91.measurableSet_circleLength l).preimage
        (P91.measurable_finiteVersion.comp measurable_circleLen))

theorem chart_mass {d : DiskState × ℂ} (hz : ‖d.2‖ < 1)
    (ha : (S41.area 2 (discOf 2 d)).map (rootMap d.2) = (d.1.2.1 : Measure ℂ)) :
    mass 2 (discOf 2 d) = (d.1.2.1 : Measure ℂ) univ := by
  have hm : Measurable (rootMap d.2) := measurable_rootMap.comp
    (measurable_const.prodMk measurable_id)
  have he := congrArg (fun μ : Measure ℂ => μ univ) ha
  simpa only [S49.mass, Measure.map_apply hm MeasurableSet.univ, preimage_univ] using he

theorem circle_pull {ν ν' : Measure ℂ} {l : ℝ} (g : DiskAut)
    (hν : ν boundaryCircleᶜ = 0) (he : ν.map (autMap g) = ν')
    (H : CircleLength ν' l) : CircleLength ν l := by
  have h := P470.circle_map H (autI g)
  have he' : ν'.map (autMap (autI g)) = ν := by
    rw [← he, Measure.map_map (measurable_autMap _) (measurable_autMap _)]
    calc
      _ = ν.map id := Measure.map_congr ((measure_eq_zero_iff_ae_notMem.1 hν).mono
        fun z hz => autI_autMap g (show ‖z‖ ≤ 1 from (not_not.1 hz : ‖z‖ = 1).le))
      _ = ν := Measure.map_id
  rwa [he'] at h

theorem marked_mass {l : ℝ} (hl : 0 < l) :
    ∀ᵐ d ∂markedDisk 2 l, mass 2 (discOf 2 d) = (d.1.2.1 : Measure ℂ) univ :=
  (chart_critical hl).2.mono fun d hd => chart_mass hd.1 hd.2.2

theorem disc_basic {l : ℝ} (hl : 0 < l) :
    SFinite (discLaw 2 l) ∧
    ∀ᵐ h ∂discLaw 2 l, CircleLength (circleLen 2 h) l ∧ 0 < mass 2 h ∧ mass 2 h < ⊤ := by
  haveI := P625.marked_sfinite l
  refine ⟨inferInstanceAs (SFinite ((markedDisk 2 l).map (discOf 2))), ?_⟩
  apply (ae_map_iff (chart_critical hl).1 ((measurable_circleLength l).inter
    ((measurableSet_lt measurable_const measurable_mass).inter
      (measurableSet_lt measurable_mass measurable_const)))).2
  filter_upwards [(chart_critical hl).2, marked_lift (P430.disk_limit l hl).2.1] with d hd hD
  have hm := chart_mass hd.1 hd.2.2
  refine ⟨?_, by change 0 < mass 2 (discOf 2 d); rw [hm]; exact hD.2.1,
    by change mass 2 (discOf 2 d) < ⊤; rw [hm]; exact measure_lt_top _ _⟩
  exact circle_pull (P607.fromPoint d.2 hd.1) (P625.length_supported _) (by
    rw [show autMap (P607.fromPoint d.2 hd.1) = rootMap d.2 from funext (P607.fromPoint_map hd.1)]
    exact hd.2.1) hD.1

def markTest (G : PField → ℝ≥0∞) (d : DiskState) : ℝ≥0∞ :=
  ∫⁻ z, G (P607.centered 2 (S05.unitField 2 d) z (-1)) ∂(d.2.1 : Measure ℂ)

theorem measurable_markTest {G : PField → ℝ≥0∞} (hG : Measurable G) :
    Measurable (markTest G) :=
  P607.measurable_finite_integral measurable_snd.fst
    (hG.comp ((P607.measurable_centered 2).comp
      (((P104.measurable_unitField 2).comp measurable_fst).prodMk
        (measurable_snd.prodMk measurable_const))))

theorem disc_integral {l : ℝ} (hl : 0 < l) {G : PField → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ h, G h ∂discLaw 2 l = ∫⁻ d, markTest G d ∂diskLaw 2 l := by
  have he := P607.disc_integral hl (hG.comp measurable_fst) 0
  change (∫⁻ h, G h ∂discLaw 2 l) = _ at he
  rw [he]
  apply lintegral_congr_ae
  filter_upwards [P607.disk_area_inside hl] with d hd
  simp only [P607.rootedTest, norm_neg, norm_one, ite_true, markTest]
  rw [Measure.restrict_eq_self_of_ae_mem (by simpa only [mem_ball_zero_iff] using hd)]
  rfl

attribute [local irreducible] markTest S04.diskState S04.diskField S04.shapeLaw

theorem sample_integral {l : ℝ} (hl : 0 < l) {G : PField → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ h, G h ∂discLaw 2 l =
      ∫⁻ ω, markTest G (diskState 2 (diskField 2 l ω)) ∂shapeLaw 2 := by
  rw [disc_integral hl hG]
  change (∫⁻ d, markTest G d ∂(shapeLaw 2).map (fun ω => diskState 2 (diskField 2 l ω))) = _
  have hm : Measurable fun ω : StripNoise => diskState 2 (diskField 2 l ω) :=
    (P101.measurable_state 2).comp (measurable_const.prodMk measurable_id)
  exact lintegral_map (μ := shapeLaw 2) (measurable_markTest hG) hm

theorem measurable_disc_integral {G : PField → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun l : Ioi (0 : ℝ) => ∫⁻ h, G h ∂discLaw 2 l := by
  haveI := P101.shape_prob (γ := 2) (Or.inr rfl)
  have hm : Measurable fun p : ℝ × StripNoise => markTest G (diskState 2 (diskField 2 p.1 p.2)) :=
    (measurable_markTest hG).comp (P101.measurable_state 2)
  have he : (fun l : Ioi (0 : ℝ) => ∫⁻ h, G h ∂discLaw 2 l) =
      fun l : Ioi (0 : ℝ) => ∫⁻ ω, markTest G (diskState 2 (diskField 2 l ω)) ∂shapeLaw 2 :=
    funext fun l => sample_integral l.property hG
  rw [he]
  have hi : Measurable fun l : ℝ => ∫⁻ ω, markTest G (diskState 2 (diskField 2 l ω)) ∂shapeLaw 2 :=
    Measurable.lintegral_prod_right (f := fun l ω => markTest G (diskState 2 (diskField 2 l ω))) hm
  exact hi.comp measurable_subtype_coe

#print axioms disc_basic
#print axioms measurable_disc_integral
end CriticalFK.P601
