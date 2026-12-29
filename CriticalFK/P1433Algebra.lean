import CriticalFK.P54EndArea
import CriticalFK.P355

/-! P1433: algebra of the multiplication charts; null sets under translations and dilations. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P1433
open S01 MoT.S03S2 P54

theorem mul_add (h : CylinderField) {u : ℂ → ℝ} (hu : Continuous u) {x : ℂ} (hx : x ≠ 0) :
    mulField (h + regular deletedPlane u, x) = mulField (h, x) + regular deletedPlane fun w => u (x * w) := by
  rw [mulField_eq _ hx, mulField_eq _ hx, comp_add (conf_mul_deleted hx) _ hu.continuousOn]

theorem mul_shift (h : CylinderField) (c : ℝ) {x : ℂ} (hx : x ≠ 0) :
    mulField (shift h c, x) = shift (mulField (h, x)) c := mul_add h continuous_const hx

theorem mul_mul (h : CylinderField) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    mulField (mulField (h, x), y) = mulField (h, x * y) := by
  rw [mulField_eq _ hy, mulField_eq _ hx, mulField_eq _ (mul_ne_zero hx hy)]
  unfold MoT.S03F1.comp
  rw [Lib.N4_6FieldCompose.pullAdd_comp (conf_mul_deleted hx).diff (conf_mul_deleted hx).inj (conf_mul_deleted hx).maps
    continuousOn_const (conf_mul_deleted hy).diff (conf_mul_deleted hy).inj (conf_mul_deleted hy).maps continuousOn_const]
  simp only [zero_add]
  congr 1
  funext z
  simp only [Function.comp_apply]
  ring

theorem translate_mul (s : ℝ) (h : CylinderField) :
    translateCylinder s h = mulField (h, (Real.exp (-s) : ℂ)) := by
  rw [mulField_eq _ (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _))]
  rfl

theorem shift_shift (h : CylinderField) (a b : ℝ) : shift (shift h a) b = shift h (a + b) := by
  ext φ; simp only [MoT.S03F1.shift_eval]; ring

theorem measurable_shift2 {P : Type*} [MeasurableSpace P] {f : P → CylinderField} {c : P → ℝ} (hf : Measurable f)
    (hc : Measurable c) : Measurable fun p => shift (f p) (c p) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  simp only [MoT.S03F1.shift_eval]
  exact (LQGMetric.measurable_distOn_iff.1 hf φ).add (hc.mul measurable_const)

theorem gauss_class : S14.SameFieldClass (gaussianReal 0 1) volume :=
  ⟨gaussianReal_absolutelyContinuous 0 one_ne_zero, gaussianReal_absolutelyContinuous' 0 one_ne_zero⟩

theorem gauss_translate {p : ℝ → Prop} (a : ℝ) (h : ∀ᵐ c ∂gaussianReal 0 1, p c) : ∀ᵐ c ∂gaussianReal 0 1, p (c + a) := by
  have h1 := gauss_class.2.ae_le h
  exact gauss_class.1.ae_le ((measurePreserving_add_right volume a).quasiMeasurePreserving.ae h1)

theorem vol_mul {p : ℂ → Prop} {a : ℂ} (ha : a ≠ 0) (h : ∀ᵐ v : ℂ, p v) : ∀ᵐ v : ℂ, p (v * a) := by
  have hq : Measure.QuasiMeasurePreserving (fun v : ℂ => v * a) volume volume := by
    refine ⟨by fun_prop, ?_⟩
    refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    rw [Measure.map_apply (by fun_prop) hN]
    have e : (fun v : ℂ => v * a) ⁻¹' N = (fun v => v * a⁻¹) '' N := by
      ext v; constructor
      · intro hv; exact ⟨v * a, hv, by field_simp⟩
      · rintro ⟨w, hw, rfl⟩; simpa [ha] using hw
    rw [e]
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (by fun_prop) h0
  exact hq.ae h

/-- A smooth function with compact support is a permitted shift. -/
theorem dirichlet_of {f : ℂ → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) f) (h2 : HasCompactSupport f)
    (h3 : tsupport f ⊆ points deletedPlane) : ∃ U : Window, IsCompact (closure (points U)) ∧
      closure (points U) ⊆ points deletedPlane ∧ S16.DirichletShift U f := by
  obtain ⟨V, hV, hs, hc, hV2⟩ := exists_open_between_and_isCompact_closure h2 deletedPlane.isOpen h3
  refine ⟨⟨V, hV⟩, hV2, hc, h1.continuous.measurable, h1.continuous.memLp_of_hasCompactSupport h2,
    (subset_tsupport f).trans hs, fun _ => f, fun _ => ⟨h1, h2, hs⟩, ?_, ?_, ?_⟩
  · simp
  · exact cauchySeq_const _
  · intro ε hε
    refine Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
    simpa [S16.shiftEnergy] using hε

/-- Sections which are null almost surely depend measurably on the parameter. -/
theorem measurableSet_ae {P X : Type*} [MeasurableSpace P] [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {S : Set (P × X)} (hS : MeasurableSet S) : MeasurableSet {p | ∀ᵐ x ∂μ, (p, x) ∈ S} :=
  measurable_measure_prodMk_left hS.compl (measurableSet_singleton 0)

end CriticalFK.P1433
