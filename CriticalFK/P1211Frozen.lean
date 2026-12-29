import CriticalFK.P1211Two
import CriticalFK.P1211Dense
import CriticalFK.P1211Push
import CriticalFK.P1211Value
import CriticalFK.P1211Fill

/-! P1211, 7: one constant base wall. Two records of one plane field, conditionally
independent given the field: the first layer and a contained other side. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1211
open S10 P801 P1065 P1081 P1183 P209 IGBlueprint.Lib IGBlueprint.Lib.SphereTopology
open LQGMetric (AEDeterminedSigma CondIndepEv)

/-- A record of the plane field, read in a smaller window. -/
theorem restrict_record {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {K g : Ω → PlaneField} {O : Ω → Window} (h : FullRecord 𝒢 P ⊤ K g O) {U : Window}
    (hO : ∀ᵐ ω ∂P, O ω ≤ U) : FullRecord 𝒢 P U (fun ω => restrictField U (K ω))
      (fun ω => restrictField U (g ω)) O where
  le := h.le
  hm := (N25_2.measurable_restrictField le_top).comp h.hm
  gm := (N25_2.measurable_restrictField le_top).comp h.gm
  om := h.om
  sub := hO
  cond := fun E hE φ => by
    have e : ⇑(asTest ⊤ φ : PlaneTest) = ⇑φ := N2_3.coe_asTest φ fun _ _ => trivial
    have := h.cond E hE (asTest ⊤ φ)
    simp only [e] at this
    simp only [N4_7.restrictField_apply le_top]
    exact this

/-- The fresh side of a field with constant mean. -/
def sample {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : S10.Wall} (hW : W.Valid) (s : Side) {K : Ω → PlaneField} (hK : Measurable K)
    (c : ℝ) (hc : ∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow W s) → ∫ ω, cis (K ω φ) ∂P =
      charGaussian (c * mass φ) (greenCov (points (sideWindow W s)) φ φ)) : SphereSample where
  Ω := Ω
  mΩ := mΩ
  P := P
  probability := inferInstance
  wall := W
  valid := hW
  side := s
  c := c
  h := fun ω => restrictField (sideWindow W s) (K ω)
  measurable_h := (N25_2.measurable_restrictField le_top).comp hK
  law_h := by
    have hm : Measurable fun ω => restrictField (sideWindow W s) (K ω) :=
      (N25_2.measurable_restrictField le_top).comp hK
    have h1 : IsProbabilityMeasure (P.map fun ω => restrictField (sideWindow W s) (K ω)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    have h2 : IsProbabilityMeasure (gffLaw (sideWindow W s) fun _ => c) :=
      N25_2.isProbabilityMeasure_gffLaw (P206.side_admissible hW s) (locInt c _)
    refine N37_4Fin.law_ext fun φ => ?_
    have e : ⇑(asTest ⊤ φ : PlaneTest) = ⇑φ := N2_3.coe_asTest φ fun _ _ => trivial
    rw [integral_map hm.aemeasurable (meas_cis φ).aestronglyMeasurable,
      P202.gff_char_const (P206.side_admissible hW s)]
    have h3 := hc (asTest ⊤ φ) (by rw [e]; exact φ.tsupport_subset)
    simp only [N4_7.restrictField_apply le_top]
    rw [h3, e, mass, e]

theorem det_trans {Ω : Type} {A G G' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (h : AEDeterminedSigma A G P) (h' : AEDeterminedSigma G G' P) : AEDeterminedSigma A G' P :=
  fun s hs => by
    obtain ⟨t, ht, e⟩ := h s hs
    obtain ⟨r, hr, e'⟩ := h' t ht
    exact ⟨r, hr, e.trans e'⟩

/-- The field in the bounded chart and the field on the side carry the same information. -/
theorem chart_det (D : SphereSample) {a : ℂ} (ha : pt a ∉ closure (D.wall.side D.side)) :
    AEDeterminedSigma (mΩ := D.mΩ) (MeasurableSpace.comap D.h inferInstance)
      (MeasurableSpace.comap (smp D ha).h inferInstance) D.P := by
  refine det_of_tests (mΩ := D.mΩ) fun φ => ?_
  obtain ⟨χ, hχ⟩ : ∃ χ, SupercriticalConformalCovariance.confPushTest (bij D.valid ha) χ = φ :=
    ⟨_, SupercriticalConformalCovariance.BiLip.PortRev.confPushTest_inverse_right _ φ⟩
  refine ⟨fun ω => (smp D ha).h ω (up χ), ?_, ?_⟩
  · let _ : MeasurableSpace D.Ω := MeasurableSpace.comap (smp D ha).h inferInstance
    exact (LQGMetric.measurable_distOn_apply _).comp (comap_measurable _)
  · filter_upwards [ext_ae (bd D ha) D.c (measurable_fk D ha) (fk_char D ha)] with ω hω
    have h1 := congrArg (fun T : Fld (punct (bU D a)) => T χ) hω
    rw [← hχ]
    exact h1.symm.trans (P1183.restrict_apply _ χ)

theorem chart_le (D : SphereSample) {a : ℂ} (ha : pt a ∉ closure (D.wall.side D.side)) :
    MeasurableSpace.comap (smp D ha).h inferInstance ≤
      MeasurableSpace.comap D.h inferInstance := by
  let _ : MeasurableSpace D.Ω := MeasurableSpace.comap D.h inferInstance
  refine measurable_iff_comap_le.1 ?_
  exact (measurable_ext _ _).comp
    ((SupercriticalConformalCovariance.ZBConformal.measurable_distPullback _).comp
      (comap_measurable D.h))

theorem vx_const (a : ℂ) (x : ℝ) : vx a (fun _ => x) = fun _ => x := by
  funext w
  by_cases h : w = 0
  · subst h
    rw [vx, Function.update_self]
    exact tendsto_const_nhds.limUnder_eq
  · exact vx_ne a _ h

/-- Null sets stay null in the bounded chart. -/
theorem chart_null (a : ℂ) {Z Y : Set ℂ} (hZ : volume Z = 0)
    (h : ∀ w ∈ Y, w ≠ 0 → bk a w ∈ Z) : volume Y = 0 := by
  have h1 : volume ((fun z : ℂ => (z - a)⁻¹) '' (Z \ {a})) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
      (measure_mono_null sdiff_subset hZ)
    intro z hz
    have hd : DifferentiableAt ℂ (fun z : ℂ => (z - a)⁻¹) z :=
      (differentiableAt_id.sub_const a).inv (sub_ne_zero.2 hz.2)
    exact (hd.restrictScalars ℝ).differentiableWithinAt
  refine measure_mono_null (t := (fun z : ℂ => (z - a)⁻¹) '' (Z \ {a}) ∪ {0}) (fun w hw => ?_)
    (measure_union_null h1 (by simp))
  by_cases h0 : w = 0
  · exact Or.inr h0
  · refine Or.inl ⟨bk a w, ⟨h w hw h0, bk_ne a h0⟩, ?_⟩
    show (bk a w - a)⁻¹ = w
    rw [bk, add_sub_cancel_right, inv_inv]

/-- Containment of windows is containment of sides, the pole included. -/
theorem side_le {V W : S10.Wall} (hV : V.Valid) (hW : W.Valid) {t s : Side}
    (h : sideWindow V t ≤ sideWindow W s) : V.side t ⊆ W.side s := by
  have h1 : V.side t \ {pole} ⊆ W.side s := by
    rintro x ⟨hx, hp⟩
    cases x using OnePoint.rec with
    | infty => exact (hp rfl).elim
    | coe w =>
      have h2 : w ∈ points (sideWindow V t) := by rw [P206.points_side]; exact hx
      have h3 : w ∈ points (sideWindow W s) := h h2
      rwa [P206.points_side] at h3
  intro x hx
  by_cases hp : x = pole
  · subst hp; exact side_regular hW s (sides hV t).openA hx h1
  · exact h1 ⟨hx, hp⟩

end CriticalFK.P1211
