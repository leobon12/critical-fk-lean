import CriticalFK.P1870Marked
import CriticalFK.P1433
import CriticalFK.P567Plan

/-! P1870: the Cameron--Martin formula for the plane field with marks 0, 1, ∞ and height e^{2t} dt. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1870
open S01 ST2 MoT.S03S2 P54 P1433

/-- The plane field with its height. -/
def lifted (p : State × ℝ) : PlaneField := shift (localField 2 p.1.1) p.2

theorem measurable_lifted : Measurable lifted :=
  measurable_plane_shift ((P11.measurable_localField 2).comp (continuous_fst.measurable.comp measurable_fst)) measurable_snd

/-- The field part of the reference measure. -/
def planeLaw : Measure PlaneField := ((Pcrit : Measure State).prod heights).map lifted
instance : SFinite planeLaw := by unfold planeLaw; infer_instance

def st (p : ShapeSample × ℂ) : State := endMarkedState (p.1, pt p.2)

theorem st_law : planeSampleLaw.map st = (Pcrit : Measure State) := planeSample_state_law ends
theorem st_meas : AEMeasurable st planeSampleLaw := (planeSampleLaw_map_sphere.symm ▸ ends.2.1).comp_measurable
  (measurable_fst.prodMk (P49.measurable_pt.comp measurable_snd))

/-- Averages of the reference measure on the samples. -/
theorem plane_int {G : PlaneField → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ h, G h ∂planeLaw = ∫⁻ q, G (lifted (st q.1, q.2)) ∂threeLaw := by
  have m : Measurable fun p : State × ℝ => G (lifted p) := hG.comp measurable_lifted
  have mI : Measurable fun s : State => ∫⁻ c, G (lifted (s, c)) ∂heights := m.lintegral_prod_right'
  have ma : AEMeasurable (fun q : (ShapeSample × ℂ) × ℝ => (st q.1, q.2)) threeLaw :=
    (st_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable
  unfold planeLaw
  rw [lintegral_map hG measurable_lifted, lintegral_prod _ m.aemeasurable, ← st_law, lintegral_map' mI.aemeasurable st_meas]
  exact (lintegral_prod _ (m.comp_aemeasurable ma)).symm

/-- Off 0 the plane field is the charged field with three marks. -/
theorem lifted_rest : ∀ᵐ q ∂threeLaw, restrictField deletedPlane (lifted (st q.1, q.2)) = chargedCylinder 2 (seenAt q.1.1 q.2 q.1.2) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae sample_field] with q hq
  have h1 : restrictField deletedPlane (localField 2 (st q.1).1 + regular ⊤ fun _ => q.2) =
      restrictField deletedPlane (localField 2 (st q.1).1) + regular deletedPlane fun _ => q.2 := by
    rw [rest_add le_top, rest_reg le_top (continuous_const.locallyIntegrable.locallyIntegrableOn _)]
  change restrictField deletedPlane (localField 2 (st q.1).1 + regular ⊤ fun _ => q.2) =
    chargedCylinder 2 (normalizedSampleField q.1 + regular deletedPlane fun _ => q.2)
  rw [h1, charged_add]
  exact congrArg (· + regular deletedPlane fun _ => q.2) hq

theorem pairing_rest (f : Test deletedPlane) (h : PlaneField) : P567.pairing f h = restrictField deletedPlane h (dirTest f) := by
  rw [MoT.S03F1.restrict_eval le_top]
  have e : (fun z => -(S16.laplace f z) / (2 * Real.pi)) = dirTest f := funext fun z => (MoT.S03J1.dirTest_neg f z).symm
  unfold P567.pairing
  rw [e]

/-- The charge at 0 does not change the pairing. -/
theorem pairing_charge (f : Test deletedPlane) (k : CylinderField) : chargedCylinder 2 k (dirTest f) = k (dirTest f) := by
  have hl : LocallyIntegrableOn (fun z : ℂ => 2 * Real.log ‖z‖) (points deletedPlane) :=
    loc_cont (continuousOn_const.mul continuousOn_lognorm)
  have h0 : regular deletedPlane (fun z : ℂ => 2 * Real.log ‖z‖) (dirTest f) = 0 := by
    rw [MoT.S03F4.regular_eval hl]
    simp only [mul_assoc]
    rw [integral_const_mul, (P354.int_log f).2, mul_zero]
  change k (dirTest f) - regular deletedPlane (fun z : ℂ => 2 * Real.log ‖z‖) (dirTest f) = _
  rw [h0, sub_zero]

theorem measurable_charged : Measurable fun k : CylinderField => chargedCylinder 2 k := by
  have e : (fun k : CylinderField => chargedCylinder 2 k) = fun k => k + -regular deletedPlane fun z => 2 * Real.log ‖z‖ := by
    funext k; rw [chargedCylinder, sub_eq_add_neg]
  rw [e]; exact Lib.N25_2.measurable_add_fld _

/-- **The formula on the plane.** -/
theorem plane_formula {f : Test deletedPlane} (h1f : (1 : ℂ) ∉ tsupport f) :
    planeLaw.map (fun h => h + regular ⊤ f) =
      planeLaw.withDensity fun h => S16.gaussianLikelihood (S16.shiftEnergy f) (P567.pairing f h) := by
  have hf : Continuous (f : ℂ → ℝ) := f.continuous
  have ma : Measurable fun h : PlaneField => h + regular ⊤ f := Lib.N25_2.measurable_add_fld _
  have mL : Measurable fun h : PlaneField => S16.gaussianLikelihood (S16.shiftEnergy f) (P567.pairing f h) :=
    (continuous_lik _).measurable.comp (P567.pairing_measurable f)
  refine Measure.ext fun N hN => ?_
  obtain ⟨N', hN', hr⟩ := read_off_zero hN
  have mN : Measurable (N.indicator (1 : PlaneField → ℝ≥0∞)) := measurable_one.indicator hN
  let H : CylinderField → ℝ≥0∞ := fun k => N'.indicator 1 (chargedCylinder 2 k)
  have hH : Measurable H := (measurable_one.indicator hN').comp measurable_charged
  have read : ∀ K : HMinusOne, N.indicator (1 : PlaneField → ℝ≥0∞) (localField 2 K) =
      N'.indicator 1 (restrictField deletedPlane (localField 2 K)) := fun K => by
    by_cases h : localField 2 K ∈ N
    · rw [indicator_of_mem h, indicator_of_mem ((hr K).2 h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (hr K).1 h)]
  have e1 : (planeLaw.map fun h => h + regular ⊤ f) N = ∫⁻ q, H (seenAt q.1.1 q.2 q.1.2 + regular deletedPlane f) ∂threeLaw := by
    have mc : Measurable fun h : PlaneField => N.indicator (1 : PlaneField → ℝ≥0∞) (h + regular ⊤ f) := mN.comp ma
    rw [← lintegral_indicator_one hN, lintegral_map mN ma, plane_int mc]
    refine lintegral_congr_ae (lifted_rest.mono fun q hq => ?_)
    obtain ⟨K1, k1⟩ := P11.localField_shift 2 (st q.1).1 q.2
    obtain ⟨K, k2⟩ := localField_add K1 hf (bounded_of hf f.hasCompactSupport)
    have k3 : lifted (st q.1, q.2) + regular ⊤ f = localField 2 K := by rw [k2, k1]; rfl
    have k4 : restrictField deletedPlane (lifted (st q.1, q.2) + regular ⊤ f) =
        chargedCylinder 2 (seenAt q.1.1 q.2 q.1.2 + regular deletedPlane f) := by
      rw [rest_add le_top, rest_reg le_top (hf.locallyIntegrable.locallyIntegrableOn _), hq, charged_add]
    change N.indicator (1 : PlaneField → ℝ≥0∞) (lifted (st q.1, q.2) + regular ⊤ f) = N'.indicator 1 _
    rw [← k4, k3, read]
  have e2 : (planeLaw.withDensity fun h => S16.gaussianLikelihood (S16.shiftEnergy f) (P567.pairing f h)) N =
      ∫⁻ q, H (seenAt q.1.1 q.2 q.1.2) * Lik (S16.shiftEnergy f) (seenAt q.1.1 q.2 q.1.2 (dirTest f)) ∂threeLaw := by
    rw [← lintegral_indicator_one hN, lintegral_withDensity_eq_lintegral_mul _ mL mN, plane_int (mL.mul mN)]
    refine lintegral_congr_ae (lifted_rest.mono fun q hq => ?_)
    obtain ⟨K1, k1⟩ := P11.localField_shift 2 (st q.1).1 q.2
    have k3 : lifted (st q.1, q.2) = localField 2 K1 := k1.symm
    have k5 : N.indicator (1 : PlaneField → ℝ≥0∞) (lifted (st q.1, q.2)) = H (seenAt q.1.1 q.2 q.1.2) := by
      change _ = N'.indicator 1 _
      rw [← hq, k3, read]
    have k6 : P567.pairing f (lifted (st q.1, q.2)) = seenAt q.1.1 q.2 q.1.2 (dirTest f) := by
      rw [pairing_rest, hq, pairing_charge]
    change S16.gaussianLikelihood _ (P567.pairing f (lifted (st q.1, q.2))) * N.indicator (1 : PlaneField → ℝ≥0∞) (lifted (st q.1, q.2)) = _
    rw [k5, k6, mul_comm]
  rw [e1, e2, marked_formula h1f hH]

/-- An independent factor which does not move. -/
theorem prod_change {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {g : α → α} (hg : Measurable g) {w : α → ℝ≥0∞} (hw : Measurable w) (h : μ.map g = μ.withDensity w) :
    (μ.prod ν).map (fun p => (g p.1, p.2)) = (μ.prod ν).withDensity fun p => w p.1 := by
  have e := Measure.map_prod_map μ ν hg measurable_id
  rw [Measure.map_id, h, prod_withDensity_left hw] at e
  exact e.symm

end CriticalFK.P1870
