import CriticalFK.P626Circle
import CriticalFK.P625Collar
import MoT.S03S2F

/-! Continuous additions preserve genuine critical boundary limits. The
same physical density multiplies both sides of a cut. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P626
open S49 P603

theorem map_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {g : X → Y} {f : Y → ℝ≥0∞}
    (hg : AEMeasurable g μ) (hf : AEMeasurable f (μ.map g)) :
    (μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f := by
  have basic {g : X → Y} {f : Y → ℝ≥0∞}
      (mg : Measurable g) (mf : Measurable f) :
      (μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f := by
    ext s hs
    rw [Measure.map_apply mg hs, withDensity_apply _ (mg hs),
      withDensity_apply _ hs, setLIntegral_map hs mf mg]
    rfl
  have eg := hg.ae_eq_mk
  have ef := ae_eq_comp hg hf.ae_eq_mk
  have efg : (f ∘ g) =ᵐ[μ] (hf.mk f ∘ hg.mk g) := by
    filter_upwards [eg, ef] with x hx hy
    exact hy.trans (congrArg (hf.mk f) hx)
  rw [withDensity_congr_ae efg,
    Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_eq eg),
    basic hg.measurable_mk hf.measurable_mk, ← Measure.map_congr eg,
    ← withDensity_congr_ae hf.ae_eq_mk]

/-- Genuine convergence, separate from the selected measure's fallback. -/
def BoundaryGood {r : ℝ} (h : Fld (ringWin r)) : Prop :=
  P291.CG Jc (chg 2 (slab r) E h)

theorem boundaryGood_add {r : ℝ} (hr : r < 1) {h : Fld (ringWin r)}
    (H : BoundaryGood h) {w : ℂ → ℝ}
    (hw : ContinuousOn w (ring r ∪ S04.boundaryCircle)) :
    BoundaryGood (h + regular (ringWin r) w) ∧
      circleLen 2 (h + regular (ringWin r) w) =
        (circleLen 2 h).withDensity (fun z => ENNReal.ofReal (Real.exp (w z))) := by
  have hwU : ContinuousOn w (points (ringWin r)) := by
    rw [P625.points_ring]
    exact hw.mono subset_union_left
  have hE : MapsTo E (points (slab r) ∪ onLine Jc)
      (ring r ∪ S04.boundaryCircle) := by
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact Or.inl (P625.points_ring r ▸ (P625.conf_angle r).maps hz)
    · exact Or.inr (norm_Er x)
  have hc := P291.cg_add (P625.flat_slab hr) H
    (hw.comp continuous_E.continuousOn hE)
  dsimp only [Function.comp_def] at hc
  have he := S03S2.chg_add 2 (P625.conf_angle r) h hwU
  refine ⟨?_, ?_⟩
  · unfold BoundaryGood
    rw [he]
    exact hc.1
  let μ := S04.boundaryCritical (slab r) Jc (chg 2 (slab r) E h)
  let e : ℝ → ℂ := fun x => E x
  have me : Measurable e := (continuous_E.comp Complex.continuous_ofReal).measurable
  have hs : (μ.map e) S04.boundaryCircleᶜ = 0 := by
    rw [Measure.map_apply me P88.meas_circle.compl]
    apply measure_mono_null (t := ∅)
    · intro x hx
      exact (hx (norm_Er x)).elim
    · exact measure_empty
  have mw := P625.aem_supported P88.meas_circle hs (hw.mono subset_union_right)
  have mf := mw.exp.ennreal_ofReal
  have hd := map_density me.aemeasurable mf
  unfold circleLen S04.boundaryInitial
  rw [ite_eq_left rfl, ite_eq_left rfl]
  change ENNReal.ofReal (S04.boundaryScale 2) •
    (S04.boundaryCritical (slab r) Jc
      (chg 2 (slab r) E (h + regular (ringWin r) w))).map e = _
  rw [he, hc.2]
  change ENNReal.ofReal (S04.boundaryScale 2) •
    (μ.withDensity ((fun z => ENNReal.ofReal (Real.exp (w z))) ∘ e)).map e = _
  rw [hd, withDensity_smul_measure]
  rfl

theorem boundaryGood_add_iff {r : ℝ} (hr : r < 1) {h : Fld (ringWin r)}
    {w : ℂ → ℝ} (hw : ContinuousOn w (ring r ∪ S04.boundaryCircle)) :
    BoundaryGood (h + regular (ringWin r) w) ↔ BoundaryGood h := by
  refine ⟨fun H => ?_, fun H => (boundaryGood_add hr H hw).1⟩
  have hh := (boundaryGood_add hr H hw.neg).1
  change BoundaryGood (h + regular (ringWin r) w +
    regular (ringWin r) (fun z => -w z)) at hh
  have hwU : ContinuousOn w (points (ringWin r)) := by
    rw [P625.points_ring]
    exact hw.mono subset_union_left
  rw [S03S2.reg_neg (S03S2.loc_cont hwU), add_neg_cancel_right] at hh
  exact hh

/-- Finite diffuse full-support circle lengths remain so after a continuous
change of density. Positivity also gives equivalence of the null sets. -/
theorem circleLength_weight {μ : Measure ℂ} {s : ℝ}
    (H : S04.CircleLength μ s) {w : ℂ → ℝ}
    (hw : ContinuousOn w S04.boundaryCircle) :
    let ν := μ.withDensity (fun z => ENNReal.ofReal (Real.exp (w z)))
    μ ≪ ν ∧ 0 < ν univ ∧ ν univ < ⊤ ∧ S04.CircleLength ν (ν univ).toReal := by
  dsimp only
  let ν := μ.withDensity (fun z => ENNReal.ofReal (Real.exp (w z)))
  haveI : IsFiniteMeasure μ := P91.CircleLength.finite H
  have mw := P625.aem_supported P88.meas_circle H.1 hw
  have hac : μ ≪ ν := withDensity_absolutelyContinuous' mw.exp.ennreal_ofReal
    (ae_of_all _ fun z => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  have hac' : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hp : 0 < ν univ := by
    apply pos_iff_ne_zero.2
    intro he
    have hμ := H.2.2.2 univ isOpen_univ ⟨1, mem_univ _, norm_one⟩
    exact hμ.ne' (hac he)
  obtain ⟨z, hz, hmax⟩ := circle_compact.exists_isMaxOn
    ⟨1, norm_one⟩ hw
  have hbound : ν ≤ ENNReal.ofReal (Real.exp (w z)) • μ := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 H.1] with x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hmax (not_not.1 hx)))
  have hfin : ν univ < ⊤ := (hbound univ).trans_lt (by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ))
  refine ⟨hac, hp, hfin, hac' H.1, (ENNReal.ofReal_toReal hfin.ne).symm,
    fun x => hac' (H.2.2.1 x), ?_⟩
  intro O hO hO'
  exact pos_iff_ne_zero.2 fun he => (H.2.2.2 O hO hO').ne' (hac he)

/-- The density in physical coordinates is independent of the boundary
chart. Only continuity on the relevant domain and circle is used. -/
theorem chart_length_add {W : Window} {r : ℝ} (hr : r < 1)
    {h : Fld W} {a : ℂ → ℂ} (ha : Conf a (ringWin r) W)
    (hc : ContinuousOn a (ring r ∪ S04.boundaryCircle))
    (hm : MapsTo a S04.boundaryCircle (points W))
    (H : BoundaryGood (chg 2 (ringWin r) a h))
    {w : ℂ → ℝ} (hw : ContinuousOn w (points W)) :
    (circleLen 2 (chg 2 (ringWin r) a (h + regular W w))).map a =
      ((circleLen 2 (chg 2 (ringWin r) a h)).map a).withDensity
        (fun z => ENNReal.ofReal (Real.exp (w z))) := by
  have hmaps : MapsTo a (ring r ∪ S04.boundaryCircle) (points W) := by
    rintro z (hz | hz)
    · exact ha.maps (P625.points_ring r ▸ hz)
    · exact hm hz
  have hadd := (boundaryGood_add hr H (hw.comp hc hmaps)).2
  dsimp only [Function.comp_def] at hadd
  rw [S03S2.chg_add 2 ha h hw, hadd]
  let μ := circleLen 2 (chg 2 (ringWin r) a h)
  have ma : AEMeasurable a μ := P625.aem_supported P88.meas_circle
    (P625.length_supported _) (hc.mono subset_union_right)
  have hs : (μ.map a) (points W)ᶜ = 0 := by
    have hW : MeasurableSet (points W) := W.isOpen.measurableSet
    rw [Measure.map_apply_of_aemeasurable ma hW.compl]
    exact measure_mono_null (fun z hz hc => hz (hm hc)) (P625.length_supported _)
  have hW : MeasurableSet (points W) := W.isOpen.measurableSet
  have hd := map_density ma (P625.aem_supported hW hs hw).exp.ennreal_ofReal
  simpa only [Function.comp_def] using hd

theorem boundaryGood_collar {h : HField} (H : P468.CriticalBoundaryFull2 h)
    {r : ℝ} {a : ℂ → ℂ} (ha : P625.Collar r a) :
    BoundaryGood (chg 2 (ringWin r) a (P625.diskP h)) := by
  unfold BoundaryGood
  rw [ha.field_aligned]
  have hk := P468.critical_boundary_full_moved H (P625.rotation (a (-1)) ha.cut_norm)
  exact (P291.cg_chart (P88.flat_half isOpen_univ) hk.1.1
    (P625.circle_edge (P625.flat_slab ha.radius.2) ha.aligned_conf
      (fun _ hx => ha.aligned_cont hx) (fun _ hx => ha.aligned_boundary hx))).1

end CriticalFK.P626

#print axioms CriticalFK.P626.boundaryGood_add
#print axioms CriticalFK.P626.boundaryGood_add_iff
#print axioms CriticalFK.P626.circleLength_weight
#print axioms CriticalFK.P626.chart_length_add
#print axioms CriticalFK.P626.boundaryGood_collar
