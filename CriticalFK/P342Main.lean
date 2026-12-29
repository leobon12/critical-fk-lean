import CriticalFK.P342Field
import CriticalFK.P342Move
import CriticalFK.P342Gauge

/-! P342: U8.2-localclass (pp. 138–139) for the repaired gauge field. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P342
open S15 MoT.S03S2

theorem gaussian_class : S14.SameFieldClass (gaussianReal 0 1) (volume : Measure ℝ) :=
  ⟨gaussianReal_absolutelyContinuous _ one_ne_zero, gaussianReal_absolutelyContinuous' _ one_ne_zero⟩

theorem freeNull_shift {U : Window} (F : Set (Fld U)) (k : Fld U) (c : ℝ) :
    shift k c ∈ P35.freeNull F ↔ k ∈ P35.freeNull F := by
  change (∀ᵐ a : ℝ, shift (shift k c) a ∉ F) ↔ ∀ᵐ a : ℝ, shift k a ∉ F
  rw [← P35.ae_add_iff c (p := fun a => shift k a ∉ F)]
  refine eventually_congr (ae_of_all _ fun a => ?_)
  have e : shift (shift k c) a = shift k (c + a) := by
    refine fext fun φ => ?_
    rw [P50.shift_apply, P50.shift_apply, P50.shift_apply]; ring
  rw [e]

/-- The class for one fixed finite end outside the patch. -/
theorem fixed_end {U : Window} {w : ℂ} (hK : IsCompact (closure (points U))) (hw : w ∉ closure (points U))
    (hne : (points U).Nonempty) (ρ : Test U) (hρ : (∫ z, ρ z) = 1) {F : Set (Fld U)} (hF : MeasurableSet F) :
    (∀ᵐ h ∂S16.maximumSampler (gaussianReal 0 1) (gaussianReal 0 1), moveTo U w h ∉ F) ↔ ordinaryHeightLaw U ρ F = 0 := by
  have hKV : IsCompact (closure (points (seen U w))) := by
    rw [seen_closure]; exact (Homeomorph.addRight w).isCompact_preimage.2 hK
  have hV0 : closure (points (seen U w)) ⊆ points deletedPlane := fun z hz => by
    rw [P50.mem_deleted]; rintro rfl
    rw [seen_closure] at hz
    have h : (0 : ℂ) + w ∈ closure (points U) := hz
    rw [zero_add] at h; exact hw h
  have hV : seen U w ≤ deletedPlane := subset_closure.trans hV0
  have hneV : (points (seen U w)).Nonempty := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨z - w, (seen_conf w).maps hz⟩
  have hσ := Lib.N25_2Pin.mass_unitTest hneV
  obtain ⟨mR, -, hc⟩ := P35.slab_class _ _ gaussian_class gaussian_class (seen U w) (unitTest (seen U w)) hKV hV0 hσ
  have hA := measurable_back U w hF
  have e0 : ∀ h : S01.CylinderField, moveTo U w h = back U w (restrictField (seen U w) h) := by
    intro h
    have hd : MoT.Conf (fun z : ℂ => z - w) U deletedPlane := ⟨(seen_conf w).diff, (seen_conf w).inj, fun z hz => hV ((seen_conf w).maps hz)⟩
    have hL : ContinuousOn (fun z : ℂ => 2 * Real.log ‖z‖) (points deletedPlane) := by
      have h := log_cont (U := deletedPlane) (w := 0) fun h => (P50.mem_deleted 0).1 h rfl
      simpa only [sub_zero] using h
    rw [back, reg_neg (loc_cont (hL.mono hV)), ← sub_eq_add_neg, comp_sub (seen_conf w) _ (hL.mono hV), comp_rest (seen_conf w) hV]
    rfl
  have s1 : (∀ᵐ h ∂S16.maximumSampler (gaussianReal 0 1) (gaussianReal 0 1), moveTo U w h ∉ F) ↔
      ordinaryHeightLaw (seen U w) (unitTest (seen U w)) (back U w ⁻¹' F) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem, ← P35.ae_congr_class hc,
      ae_map_iff (p := fun k => k ∉ back U w ⁻¹' F) mR.aemeasurable hA.compl]
    refine eventually_congr (ae_of_all _ fun h => ?_)
    rw [e0]; rfl
  have s2 : (∀ᵐ k ∂S01.pinnedReference (seen U w) (unitTest (seen U w)), k ∈ P35.freeNull (back U w ⁻¹' F)) ↔
      ∀ᵐ k ∂S01.pinnedReference (seen U w) (unitTest (seen U w)), back U w k ∈ P35.freeNull F := by
    refine eventually_congr (ae_of_all _ fun k => eventually_congr (ae_of_all _ fun c => ?_))
    change back U w (shift k c) ∉ F ↔ _
    rw [back_shift]
  exact s1.trans ((P35.ordinary_free _ hA).trans (s2.trans ((move_null hK hw hne ρ hρ _ hσ (P35.measurableSet_freeNull hF)
    (freeNull_shift F)).trans (P35.ordinary_free ρ hF).symm)))

abbrev Radial := (S01.ShapeSample × ℝ) × ℝ
def radialLaw : Measure Radial := (S01.shapeLaw.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)
instance : IsProbabilityMeasure radialLaw := by unfold radialLaw; infer_instance

/-- The cylinder field of a sample; the position is drawn before the height. -/
def cylinderOf (y : Radial) : S01.CylinderField := S01.translateCylinder y.1.2 (shift (S01.cylinderShape 0 y.1.1) y.2)

def swapLast (y : Radial) : Radial := ((y.1.1, y.2), y.1.2)

theorem mp_swapLast : MeasurePreserving swapLast radialLaw radialLaw := by
  have h1 := measurePreserving_prodAssoc S01.shapeLaw (gaussianReal 0 1) (gaussianReal 0 1)
  have h2 := (MeasurePreserving.id S01.shapeLaw).prod
    (Measure.measurePreserving_swap (μ := gaussianReal 0 1) (ν := gaussianReal 0 1))
  exact (h1.symm (MeasurableEquiv.prodAssoc)).comp (h2.comp h1)

theorem cylinderOf_law : radialLaw.map cylinderOf = S16.maximumSampler (gaussianReal 0 1) (gaussianReal 0 1) := by
  rw [S16.maximumSampler]
  change _ = radialLaw.map _
  conv_rhs => rw [← mp_swapLast.map_eq]
  rw [Measure.map_map P35.measurable_sampler mp_swapLast.measurable]
  rfl

theorem measurable_cylinderOf : Measurable cylinderOf := by
  have g1 : Measurable fun y : Radial => S01.cylinderShape 0 y.1.1 :=
    (P44.measurable_cylinderShape_fixed 0).comp measurable_fst.fst
  have g2 : Measurable fun y : Radial => y.2 := measurable_snd
  have g3 : Measurable fun y : Radial => y.1.2 := measurable_fst.snd
  exact P35.measurable_moved g1 g2 g3

/-- The sample of the field without J. -/
abbrev FieldSample := Radial × ℂ
def fieldLaw : Measure FieldSample := radialLaw.prod planarGauge

theorem field_null {U : Window} {R : ℝ} (hK : IsCompact (closure (points U))) (hR : closure (points U) ⊆ Metric.ball 0 R)
    (hne : (points U).Nonempty) (ρ : Test U) (hρ : (∫ z, ρ z) = 1) (J : S10.AuxiliaryField) {F : Set (Fld U)}
    (hF : MeasurableSet F) :
    (∀ᵐ x ∂fieldLaw, R < ‖x.2‖ → restrictField U (gaugeField (x, J)) ∉ F) ↔ ordinaryHeightLaw U ρ F = 0 := by
  have mG : Measurable fun x : FieldSample => restrictField U (gaugeField (x, J)) :=
    (Lib.N2_3R.measurable_restrictField le_top).comp (measurable_gaugeField.comp (measurable_id.prodMk measurable_const))
  have mP : MeasurableSet {x : FieldSample | R < ‖x.2‖ → restrictField U (gaugeField (x, J)) ∉ F} := by
    have h1 : MeasurableSet {x : FieldSample | R < ‖x.2‖} := measurable_snd (measurableSet_far R)
    have e : {x : FieldSample | R < ‖x.2‖ → restrictField U (gaugeField (x, J)) ∉ F} =
        {x : FieldSample | R < ‖x.2‖}ᶜ ∪ (fun x : FieldSample => restrictField U (gaugeField (x, J))) ⁻¹' Fᶜ := by
      ext x; exact imp_iff_not_or
    rw [e]; exact h1.compl.union (mG hF.compl)
  have hgood : ∀ᵐ y ∂radialLaw, MoT.S06O2.GoodPath (S01.radialDeficit 0 y.1.1) :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (P49.radialDeficit_good.mono fun ω h => h 0))
  have inner : ∀ w : ℂ, R < ‖w‖ → ((∀ᵐ y ∂radialLaw, restrictField U (gaugeField ((y, w), J)) ∉ F) ↔ ordinaryHeightLaw U ρ F = 0) := by
    intro w hw
    have hwc : w ∉ closure (points U) := fun h => by
      have := hR h
      rw [Metric.mem_ball, dist_zero_right] at this
      exact absurd this hw.not_gt
    have hwU : w ∉ points U := fun h => hwc (subset_closure h)
    rw [← fixed_end hK hwc hne ρ hρ hF, ← cylinderOf_law,
      ae_map_iff (p := fun h => moveTo U w h ∉ F) measurable_cylinderOf.aemeasurable (measurable_moveTo hwU hF.compl)]
    refine eventually_congr (hgood.mono fun y hy => ?_)
    rw [rest_gauge (ω := ((y, w), J)) hy hwU]; rfl
  have h1 := Measure.ae_prod_iff_ae_ae (μ := radialLaw) (ν := planarGauge)
    (p := fun x : FieldSample => R < ‖x.2‖ → restrictField U (gaugeField (x, J)) ∉ F) mP
  have h2 := Measure.ae_ae_comm (μ := radialLaw) (ν := planarGauge)
    (p := fun y w => R < ‖w‖ → restrictField U (gaugeField ((y, w), J)) ∉ F) mP
  rw [fieldLaw, h1, h2]
  constructor
  · intro h
    by_contra hn
    refine planar_far R ?_
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with w hw hlt
    exact hn ((inner w hlt).1 (hw.mono fun y hy => hy hlt))
  · intro h
    refine ae_of_all _ fun w => ?_
    by_cases hlt : R < ‖w‖
    · exact ((inner w hlt).2 h).mono fun y hy _ => hy
    · exact ae_of_all _ fun y hy => absurd hy hlt

/-- The law of the restricted field, before J. -/
def farField (U : Window) (R : ℝ) (J : S10.AuxiliaryField) : Measure (Fld U) :=
  (fieldLaw.restrict {x | R < ‖x.2‖}).map (fun x => restrictField U (gaugeField (x, J)))

theorem localclass : U8_2_localclass := by
  intro U R ρ hK hR hρ
  have hne : (points U).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h0 : ∀ z, ρ z = 0 := fun z => by
      by_contra hz
      have : z ∈ points U := ρ.tsupport_subset (subset_tsupport _ hz)
      rw [h] at this; exact this
    simp only [h0, integral_zero] at hρ
    exact zero_ne_one hρ
  refine ⟨exterior_prob R, measurable_gaugePair U, ?_⟩
  obtain ⟨J⟩ : Nonempty S10.AuxiliaryField := nonempty_of_isProbabilityMeasure S10.auxiliaryLaw
  let G : FieldSample → Fld U := fun x => restrictField U (gaugeField (x, J))
  have mG : Measurable G :=
    (Lib.N2_3R.measurable_restrictField le_top).comp (measurable_gaugeField.comp (measurable_id.prodMk measurable_const))
  have hE : MeasurableSet {x : FieldSample | R < ‖x.2‖} := measurable_snd (measurableSet_far R)
  have hc : S14.SameFieldClass (farField U R J) (ordinaryHeightLaw U ρ) := by
    have key : ∀ F : Set (Fld U), MeasurableSet F → (farField U R J F = 0 ↔ ordinaryHeightLaw U ρ F = 0) := by
      intro F hF
      rw [← field_null hK hR hne ρ hρ J hF, farField, measure_eq_zero_iff_ae_notMem,
        ae_map_iff (p := fun k => k ∉ F) mG.aemeasurable hF.compl, ae_restrict_iff' hE]
      rfl
    exact ⟨Measure.AbsolutelyContinuous.mk fun F hF h => (key F hF).2 h,
      Measure.AbsolutelyContinuous.mk fun F hF h => (key F hF).1 h⟩
  have mJ := P200.Aux.measurable_part U
  have hf1 : SFinite fieldLaw := by unfold fieldLaw; infer_instance
  have hf2 : SFinite (farField U R J) := by unfold farField; infer_instance
  have hf3 : SFinite S01.wholePlaneLaw := by unfold S01.wholePlaneLaw; infer_instance
  have hf4 : SFinite (ordinaryHeightLaw U ρ) := by unfold ordinaryHeightLaw S01.pinnedReference; infer_instance
  have hlaw : prototypePairLaw U R = (gaugeLaw {ω | R < ‖gaugeEnd ω‖})⁻¹ •
      (farField U R J).prod (S10.auxiliaryLaw.map (S10.localField U)) := by
    have e1 : gaugeLaw.restrict {ω | R < ‖gaugeEnd ω‖} = (fieldLaw.restrict {x | R < ‖x.2‖}).prod S10.auxiliaryLaw := by
      have e2 : {ω : GaugeSample | R < ‖gaugeEnd ω‖} = {x : FieldSample | R < ‖x.2‖} ×ˢ univ := by ext ω; simp [gaugeEnd]
      rw [e2]
      change (fieldLaw.prod S10.auxiliaryLaw).restrict _ = _
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have e3 : gaugePair U = Prod.map G (S10.localField U) := rfl
    rw [prototypePairLaw, exterior_eq, Measure.map_smul, e1, e3, ← Measure.map_prod_map _ _ mG mJ]
    · rfl
    · exact (measurable_gaugePair U).aemeasurable
  have h0 : (gaugeLaw {ω | R < ‖gaugeEnd ω‖})⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  rw [hlaw]
  refine ⟨Measure.AbsolutelyContinuous.trans Measure.smul_absolutelyContinuous (hc.1.prod Measure.AbsolutelyContinuous.rfl),
    (hc.2.prod Measure.AbsolutelyContinuous.rfl).trans (Measure.absolutelyContinuous_smul h0)⟩

#print axioms localclass
end CriticalFK.P342
