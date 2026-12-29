import CriticalFK.P1626Field
import CriticalFK.P701Plan
import CriticalFK.P705Areas
import CriticalFK.P321Main
import CriticalFK.P1433
import CriticalFK.P46VInputs

/-! P1626, part 4: the coupling of the field of the sphere of area one with a field from the class of spheres of random
area. The field of area one is moved by an independent Gaussian multiple of a smooth function supported in a ball off U;
its new law is in the class, because the old area constant is kept (`marked_ae`). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1626
open S01 P321 P54 MoT.S03S2

theorem inputE : S01.E2_1 := reference_limits_of_local P46.compact_chart_local_limits

instance : IsProbabilityMeasure planeSampleLaw := by
  refine ⟨?_⟩
  have h : (planeSampleLaw.map Prod.fst) univ = shapeLaw univ := by rw [planeSampleLaw_fst P705.h26]
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
  exact h.trans measure_univ

theorem fld_ae : AEMeasurable fld planeSampleLaw := by
  have h : AEMeasurable (fun p : ShapeSample × ℂ => endMarkedState (p.1, pt p.2)) planeSampleLaw :=
    (planeSampleLaw_map_sphere.symm ▸ P1433.ends.2.1 : AEMeasurable endMarkedState
      (planeSampleLaw.map fun p => (p.1, pt p.2))).comp_measurable
        (measurable_fst.prodMk (P49.measurable_pt.comp measurable_snd))
  exact ((P11.measurable_localField 2).comp continuous_fst.measurable).comp_aemeasurable h

theorem fld_law : planeSampleLaw.map fld = P701.unitRealLaw := by
  have h : AEMeasurable (fun p : ShapeSample × ℂ => endMarkedState (p.1, pt p.2)) planeSampleLaw :=
    (planeSampleLaw_map_sphere.symm ▸ P1433.ends.2.1 : AEMeasurable endMarkedState
      (planeSampleLaw.map fun p => (p.1, pt p.2))).comp_measurable
        (measurable_fst.prodMk (P49.measurable_pt.comp measurable_snd))
  rw [P701.unitRealLaw, ← planeSample_state_law P1433.ends]
  exact (AEMeasurable.map_map_of_aemeasurable
    ((P11.measurable_localField 2).comp continuous_fst.measurable).aemeasurable h).symm

/-- A measurable version of the field. -/
def fld₀ : ShapeSample × ℂ → PlaneField := fld_ae.mk fld

theorem fld₀_measurable : Measurable fld₀ := fld_ae.measurable_mk
theorem fld₀_eq : ∀ᵐ p ∂planeSampleLaw, fld p = fld₀ p := fld_ae.ae_eq_mk
theorem fld₀_law : planeSampleLaw.map fld₀ = P701.unitRealLaw := by
  rw [← fld_law]; exact (Measure.map_congr fld₀_eq).symm

/-- The added function. -/
def push (w : ℂ) {δ : ℝ} (hδ : 0 < δ) (q : (ShapeSample × ℂ) × ℝ) (z : ℂ) : ℝ :=
  q.2 * way w hδ (pick w hδ q.1.2) (q.1.2 * z)

theorem push_cont (w : ℂ) {δ : ℝ} (hδ : 0 < δ) (q : (ShapeSample × ℂ) × ℝ) : Continuous (push w hδ q) :=
  continuous_const.mul ((way w hδ (pick w hδ q.1.2)).continuous.comp (continuous_const.mul continuous_id))

theorem push_measurable (w : ℂ) {δ : ℝ} (hδ : 0 < δ) : Measurable fun q => (regular ⊤ (push w hδ q) : PlaneField) := by
  have h : Measurable fun q : ℕ × (ℂ × ℝ) =>
      (regular ⊤ (fun z => q.2.2 * way w hδ q.1 (q.2.1 * z)) : PlaneField) := by
    refine measurable_from_prod_countable_right fun n => ?_
    apply LQGMetric.measurable_distOn_iff.mpr
    intro φ
    have hg : Continuous (way w hδ n) := (way w hδ n).continuous
    have hφ : Continuous φ := φ.continuous
    have e : ∀ q : ℂ × ℝ, (regular ⊤ (fun z => q.2 * way w hδ n (q.1 * z)) : PlaneField) φ =
        q.2 * ∫ z, way w hδ n (q.1 * z) * φ z := by
      intro q
      have hc : Continuous fun z => q.2 * way w hδ n (q.1 * z) := by fun_prop
      rw [reg_apply (loc_cont hc.continuousOn), ← integral_const_mul]
      simp only [mul_assoc]
    simp only [e]
    have hm : Continuous fun p : ℂ × ℂ => way w hδ n (p.1 * p.2) * φ p.2 := by fun_prop
    have hi : Measurable fun x : ℂ => ∫ z, way w hδ n (x * z) * φ z :=
      (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).measurable
    exact measurable_snd.mul (hi.comp measurable_fst)
  exact h.comp (((pick_measurable w hδ).comp measurable_fst.snd).prodMk (measurable_fst.snd.prodMk measurable_snd))

/-- The class of the fields of random area, read on the samples, with the height counted from the shape. -/
theorem free_ae {B : Set PlaneField} (hB : MeasurableSet B) (h0 : P701.freeRealLaw B = 0) :
    ∀ᵐ q ∂planeSampleLaw.prod gam, shift (fld₀ q.1) (q.2 - oldC q.1.1) ∉ B := by
  have hS : Measurable fun p : PlaneField × ℝ => shift p.1 p.2 := Lib.N25_2.measurable_shiftMap
  have hf := fld₀_measurable
  have hF : Measurable (Prod.map fld₀ (id : ℝ → ℝ)) := hf.prodMap measurable_id
  have e : P701.freeRealLaw = (planeSampleLaw.prod gam).map fun q => shift (fld₀ q.1) q.2 := by
    have := Measure.map_prod_map planeSampleLaw gam hf measurable_id
    rw [Measure.map_id, fld₀_law] at this
    rw [P701.freeRealLaw, this, Measure.map_map hS hF]
    rfl
  have h1 : ∀ᵐ q ∂planeSampleLaw.prod gam, shift (fld₀ q.1) q.2 ∉ B := by
    rw [e] at h0
    exact ae_of_ae_map (hS.comp hF).aemeasurable (measure_eq_zero_iff_ae_notMem.1 h0)
  have hm : Measurable fun q : (ShapeSample × ℂ) × ℝ => shift (fld₀ q.1) (q.2 - oldC q.1.1) :=
    hS.comp ((hf.comp measurable_fst).prodMk (measurable_snd.sub (measurable_oldC.comp measurable_fst.fst)))
  refine (Measure.ae_prod_iff_ae_ae (hm hB.compl)).2 ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with p hp
  have hg : gam.map (fun c => c - oldC p.1) ≪ gam := by
    rw [gaussianReal_map_sub_const]
    exact (gaussianReal_absolutelyContinuous _ one_ne_zero).trans (gaussianReal_absolutelyContinuous' _ one_ne_zero)
  exact ae_of_ae_map (measurable_id.sub_const _).aemeasurable (hg.ae_le hp)

/-- The moved field has a law in the class of the fields of random area. -/
theorem moved_ae {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hw : δ < ‖w‖) {B : Set PlaneField} (hB : MeasurableSet B)
    (h0 : P701.freeRealLaw B = 0) :
    ∀ᵐ q ∂planeSampleLaw.prod gam, fld₀ q.1 + regular ⊤ (push w hδ q) ∉ B := by
  have h1 : ∀ᵐ q ∂planeSampleLaw.prod gam, fld q.1 = fld₀ q.1 := Measure.quasiMeasurePreserving_fst.ae fld₀_eq
  have h2 : ∀ᵐ q ∂planeSampleLaw.prod gam, Rep q.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae (planeSampleLaw_ae_shape P705.h26 critical_round_rep)
  have h3 : ∀ᵐ q ∂planeSampleLaw.prod gam, q.1.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (planeSampleLaw_nonzero P705.h26 P46.compact_chart_local_limits)
  have key := ae_all_iff.2 fun n => marked_ae inputE (way_direction hδ hw n) ((free_ae hB h0).and (h1.and h2))
  filter_upwards [key, h1, h2, h3] with q hq e1 r1 hx
  obtain ⟨a1, a2, a3⟩ := hq (pick w hδ q.1.2)
  have e := fld_move (g := way w hδ (pick w hδ q.1.2)) hx q.2 r1 a3
  rw [← a2] at a1
  rw [← e1]
  change fld (q.1.1, q.1.2) + _ ∉ B
  exact e ▸ a1

theorem push_weyl {w : ℂ} {δ : ℝ} (hδ : 0 < δ) {U : Window} (hU : Disjoint (Metric.ball w (2 * δ)) (U : Set ℂ))
    {q : (ShapeSample × ℂ) × ℝ} (hx : q.1.2 ≠ 0) : I01.IsWeylChange U 0 fun z => -push w hδ q z := by
  refine ⟨?_, ⟨0, ?_⟩, fun z hz => ?_⟩
  · exact (contDiff_const.mul ((way w hδ (pick w hδ q.1.2)).contDiff.comp (contDiff_const.mul contDiff_id))).neg
  · simp only [sub_zero]
    exact (((way w hδ (pick w hδ q.1.2)).hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ _ hx)).mul_left
      (f := fun _ => q.2)).neg
  · change -(q.2 * _) = 0
    rw [way_zero hδ hx fun h => disjoint_left.1 hU h hz, mul_zero, neg_zero]

/-- **Piece 7 of the plan of P701.** No hypotheses. -/
theorem Gap7_of : CriticalFK.P701.Gap7 := by
  rintro U ⟨V, hV, hne, hd⟩
  obtain ⟨w, hw, hw0⟩ := (dense_compl_singleton (0 : ℂ)).inter_open_nonempty V hV hne
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hV w hw
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨δ, hδ, h1, h2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ‖w‖ ∧ 2 * δ ≤ r :=
    ⟨min (‖w‖ / 2) (r / 2), by positivity, (min_le_left _ _).trans_lt (by linarith),
      by linarith [min_le_right (‖w‖ / 2) (r / 2)]⟩
  have hU : Disjoint (Metric.ball w (2 * δ)) (U : Set ℂ) := hd.mono_left ((Metric.ball_subset_ball h2).trans hb)
  have m2 : Measurable fun q : (ShapeSample × ℂ) × ℝ => fld₀ q.1 := fld₀_measurable.comp measurable_fst
  have m1 : Measurable fun q : (ShapeSample × ℂ) × ℝ => fld₀ q.1 + regular ⊤ (push w hδ q) :=
    MoT.S03S2.meas_add m2 (push_measurable w hδ)
  have hm := m1.prodMk m2
  refine ⟨(planeSampleLaw.prod gam).map fun q => (fld₀ q.1 + regular ⊤ (push w hδ q), fld₀ q.1),
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hm]
    refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
    rw [Measure.map_apply (measurable_fst.comp hm) hB]
    exact measure_eq_zero_iff_ae_notMem.2 (moved_ae hδ h1 hB h0)
  · rw [Measure.map_map measurable_snd hm]
    change (planeSampleLaw.prod gam).map (fld₀ ∘ Prod.fst) = _
    rw [← Measure.map_map fld₀_measurable measurable_fst, Measure.map_fst_prod, measure_univ, one_smul, fld₀_law]
  · have i2 : StandardBorelSpace ShapeSample := shape_standard
    have i3 : Nonempty ShapeSample := ⟨zeroShapeSample⟩
    refine Lib.N77_5FinPrd.ae_down hm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (planeSampleLaw_nonzero P705.h26 P46.compact_chart_local_limits)] with q hx
    refine ⟨fun z => -push w hδ q z, push_weyl hδ hU hx, ?_⟩
    have hc := push_cont w hδ q
    change fld₀ q.1 = fld₀ q.1 + regular ⊤ (push w hδ q) + regular ⊤ (fun z => -push w hδ q z)
    rw [reg_neg (loc_cont hc.continuousOn), add_neg_cancel_right]

end CriticalFK.P1626

#print axioms CriticalFK.P1626.Gap7_of
