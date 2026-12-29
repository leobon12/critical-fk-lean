import CriticalFK.P619Core
import CriticalFK.P619Slab

/-! P619: heights of the field, almost sure properties of a cut and of the sample. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S49 S08 S01

variable {G : Set ChainShape}

instance input_prob [IsProbabilityMeasure (chainShapeLaw whole)] : IsProbabilityMeasure (palmShapeInput whole) := by unfold palmShapeInput; infer_instance

theorem gEll_shift (hG : ∀ a ∈ G, Good a) (h : CField) (m : ℝ) (y : ℝ × ChainShape) :
    gEll G (shift h m, y) = ENNReal.ofReal (Real.exp m) * gEll G (h, y) := by
  have h2 : chg 2 pWin (gChart G y) (shift h m) = shift (chg 2 pWin (gChart G y) h) m :=
    S03S2.chg_add 2 (gChart_conf hG y) h (u := fun _ => m) continuousOn_const
  rw [gEll, h2, perim_shift]; rfl

theorem gEll_height (hG : ∀ a ∈ G, Good a) (ω : ShapeSample) (m c : ℝ) (y : ℝ × ChainShape) :
    (gEll G (twoEndedAt (c + m, ω), y)).toReal = Real.exp m * (gEll G (twoEndedAt (c, ω), y)).toReal := by
  have h := gEll_shift hG (twoEndedAt (c, ω)) m y
  rw [P602.shift_twoEndedAt] at h
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem ae_starts [IsProbabilityMeasure (chainShapeLaw whole)] : ∀ᵐ x ∂plaw, Starts x.1 :=
  (measurePreserving_fst (μ := shapeLaw) (ν := chainShapeLaw whole)).quasiMeasurePreserving.ae P44.radial_starts_ae

theorem ae_shape [IsProbabilityMeasure (chainShapeLaw whole)] {p : ChainShape → Prop} (h : ∀ᵐ a ∂chainShapeLaw whole, p a) : ∀ᵐ x ∂plaw, p x.2 :=
  (measurePreserving_snd (μ := shapeLaw) (ν := chainShapeLaw whole)).quasiMeasurePreserving.ae h

theorem measurable_at (t : ℝ) : Measurable fun x : ℝ × Smp => (twoEndedAt (x.1, x.2.1), t, x.2.2) :=
  (P602.measurable_twoEndedAt.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk (measurable_const.prodMk measurable_snd.snd)

/-- First the height of the field, then the sample. -/
theorem prod_symm [IsProbabilityMeasure (chainShapeLaw whole)] {f : CField × ℝ × ChainShape → ℝ≥0∞} (hf : Measurable f) (t : ℝ) :
    ∫⁻ x, f (twoEndedAt (x.1, x.2.1), t, x.2.2) ∂((2 : ℝ≥0∞) • (volume : Measure ℝ)).prod plaw =
      ∫⁻ x : Smp, ∫⁻ m, f (twoEndedAt (m, x.1), t, x.2) ∂((2 : ℝ≥0∞) • (volume : Measure ℝ)) ∂plaw :=
  lintegral_prod_symm (fun x : ℝ × Smp => f (twoEndedAt (x.1, x.2.1), t, x.2.2)) (hf.comp (measurable_at t)).aemeasurable

/-- Almost every cut has its shape in `G`. -/
theorem ae_read {J : Measure (Rec deletedPlane)} (hJ : SphereCut J) (hC : E4_chain) (mG : MeasurableSet G) (hG1 : ∀ᵐ a ∂chainShapeLaw whole, a ∈ G) :
    ∀ᵐ r ∂J, (readCut r.1).2.2 ∈ G := by
  have := hC.1
  have m0 : Measurable fun r : Rec deletedPlane => readCut r.1 := measurable_readCut.comp measurable_fst
  set I : ChainShape → ℝ≥0∞ := fun a => if a ∈ G then 0 else 1 with hI
  have mI : Measurable I := Measurable.ite mG measurable_const measurable_const
  set f : CField × ℝ × ChainShape → ℝ≥0∞ := fun p => I p.2.2
  have mf : Measurable f := mI.comp measurable_snd.snd
  have h2 : ∀ t : ℝ, ∫⁻ x : ℝ × Smp, f (twoEndedAt (x.1, x.2.1), t, x.2.2) ∂((2 : ℝ≥0∞) • (volume : Measure ℝ)).prod plaw = 0 := fun t => by
    rw [prod_symm mf t]
    refine (lintegral_congr_ae (g := fun _ => (0 : ℝ≥0∞)) ?_).trans lintegral_zero
    filter_upwards [ae_shape hG1] with x hx
    have hx0 : I x.2 = 0 := ite_eq_left hx
    show ∫⁻ _, I x.2 ∂((2 : ℝ≥0∞) • (volume : Measure ℝ)) = 0
    rw [hx0, lintegral_zero]
  have h1 : ∫⁻ r, f (readCut r.1) ∂J = 0 :=
    (link_lintegral hJ hC mf).trans (mul_eq_zero_of_right _ ((lintegral_congr (g := fun _ => (0 : ℝ≥0∞)) h2).trans lintegral_zero))
  filter_upwards [(lintegral_eq_zero_iff (mf.comp m0)).1 h1] with r hr
  by_contra hc
  have h4 : I (readCut r.1).2.2 = 0 := hr
  rw [show I (readCut r.1).2.2 = 1 from ite_eq_right hc] at h4
  exact one_ne_zero h4

/-- The total area is positive and finite. -/
theorem ae_total : ∀ᵐ ω ∂shapeLaw, 0 < criticalTotal ω ∧ criticalTotal ω < ⊤ := by
  obtain ⟨s, hs, -, h⟩ := total_moment
  have m1 : Measurable fun ω => criticalTotal ω := measurable_cylS MeasurableSet.univ
  filter_upwards [ae_lt_top (m1.pow_const s) h.ne, ae_lt_top (m1.pow_const (-1)) (total_neg one_pos).ne] with ω h1 h2
  constructor
  · rw [pos_iff_ne_zero]; intro h0
    rw [h0, ENNReal.zero_rpow_of_neg (by norm_num)] at h2; exact lt_irrefl _ h2
  · rw [lt_top_iff_ne_top]; intro h0
    rw [h0, ENNReal.top_rpow_of_pos hs] at h1; exact lt_irrefl _ h1

theorem sphere_height {ω : ShapeSample} (h : 0 < criticalTotal ω ∧ criticalTotal ω < ⊤) :
    ENNReal.ofReal (Real.exp (2 * (-Real.log (criticalTotal ω).toReal / 2))) * criticalTotal ω = 1 := by
  have h1 : 0 < (criticalTotal ω).toReal := ENNReal.toReal_pos h.1.ne' h.2.ne
  rw [mul_div_cancel₀ _ (two_ne_zero), Real.exp_neg, Real.exp_log h1, ENNReal.ofReal_inv_of_pos h1, ENNReal.ofReal_toReal h.2.ne,
    ENNReal.inv_mul_cancel h.1.ne' h.2.ne]

theorem seamLen_eq (t : ℝ) (x : Smp) (hx : x.2 ∈ G) : seamLen t x = (gEll G (twoEndedAt (-Real.log (criticalTotal x.1).toReal / 2, x.1), t, x.2)).toReal := by
  rw [gEll_eq hx]; rfl

end CriticalFK.P619
