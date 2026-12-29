import CriticalFK.S16DefsGaussianSamplers
import CriticalFK.P50FieldBasics
import IGBlueprint.Lib.N40_4FinPsh
import MoT.S03J1B

/-! P354: the potential and the energy of `-Δf/2π`, for `f` with support in a slab of the cylinder. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P354
open MoT.S03F1 MoT.S03J1

variable {U : Window}

theorem dirTest_off (f : Test U) {z : ℂ} (hz : z ∉ tsupport f) : dirTest f z = 0 := by
  have h (v : ℂ) : d2 f v z = 0 := by
    have h1 := tsupport_fderiv_apply_subset ℝ (f := (f : ℂ → ℝ)) v
    have h2 := tsupport_fderiv_apply_subset ℝ (f := fun w => fderiv ℝ (f : ℂ → ℝ) w v) v
    exact image_eq_zero_of_notMem_tsupport fun h => hz (h1 (h2 h))
  rw [dirTest_neg, negLap, h, h]; simp

theorem dirichletPairing_eq (f : Test deletedPlane) (h : S01.CylinderField) : S16.dirichletPairing f h = h (dirTest f) := rfl

theorem int_log (f : Test deletedPlane) :
    Integrable (fun w => Real.log ‖w‖ * dirTest f w) ∧ ∫ w, Real.log ‖w‖ * dirTest f w = 0 := by
  have e : ∀ w, Real.log ‖w‖ * dirTest f w = -(kerC 0 w * dirTest f w) := fun w => by
    unfold kerC; rw [zero_sub, norm_neg]; ring
  simp only [e]
  refine ⟨(int_kerC _ _).neg, ?_⟩
  rw [integral_neg, green, test_off f fun h => (P50.mem_deleted 0).1 h rfl, neg_zero]

/-- Affine functions of the height coordinate pair to zero with `-Δf/2π`. -/
theorem int_affine (f : Test deletedPlane) (a b : ℝ) : Integrable (fun w => (a + b * Real.log ‖w‖) * dirTest f w) ∧
    ∫ w, (a + b * Real.log ‖w‖) * dirTest f w = 0 := by
  obtain ⟨i1, h1⟩ := int_log f
  have i0 := integrable_test (dirTest f)
  have e : ∀ w, (a + b * Real.log ‖w‖) * dirTest f w = a * dirTest f w + b * (Real.log ‖w‖ * dirTest f w) := fun w => by ring
  simp only [e]
  refine ⟨(i0.const_mul a).add (i1.const_mul b), ?_⟩
  rw [integral_add (i0.const_mul a) (i1.const_mul b), integral_const_mul, integral_const_mul, int_dir, h1]; simp

/-- **The potential**, for a kernel which differs from `-log|z-w|` by an affine function of the height of `w` in the slab. -/
theorem potential {K : ℂ → ℂ → ℝ} (f : Test deletedPlane) {z : ℂ}
    (h : ∃ a b : ℝ, ∀ w ∈ tsupport f, K z w = kerC z w + (a + b * Real.log ‖w‖)) : potT K (dirTest f) z = f z := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨i1, h1⟩ := int_affine f a b
  have e : ∀ w, K z w * dirTest f w = kerC z w * dirTest f w + (a + b * Real.log ‖w‖) * dirTest f w := fun w => by
    by_cases hw : w ∈ tsupport f
    · rw [h w hw]; ring
    · rw [dirTest_off f hw]; ring
  unfold potT
  simp only [e]
  rw [integral_add (int_kerC _ _) i1, green, h1, add_zero]

theorem norm_sq_dual (L : ℂ →L[ℝ] ℝ) : ‖L‖ ^ 2 = L 1 ^ 2 + L Complex.I ^ 2 := by
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ ℂ).surjective L
  rw [LinearIsometryEquiv.norm_map, InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.inner]; ring

theorem energy (f : Test U) : ∫ z, f z * negLap f z = S16.shiftEnergy f := by
  have h := Lib.N40_4Fin.energy_eq (zs f)
  change LQGMetric.gradEnergy (f : ℂ → ℝ) = ∫ z, f z * negLap f z at h
  rw [← h, LQGMetric.gradEnergy, S16.shiftEnergy, one_div]
  simp only [norm_sq_dual]

theorem shiftEnergy_nonneg (f : ℂ → ℝ) : 0 ≤ S16.shiftEnergy f :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

theorem points_slab (m : ℝ) : points (S01.slabWindow (-m) m) = {z : ℂ | z ≠ 0 ∧ Real.log ‖z‖ ∈ Ioo (-m) m} := by
  refine IsOpen.interior_eq ?_
  have h : ContinuousOn (fun z : ℂ => Real.log ‖z‖) ({0}ᶜ) :=
    ContinuousOn.log continuous_norm.continuousOn fun _ hz => norm_ne_zero_iff.2 hz
  exact h.isOpen_inter_preimage isOpen_compl_singleton isOpen_Ioo

/-- The shift does not change the reading outside the slab. -/
theorem exterior_shift {f : ℂ → ℝ} (hf : S16.smoothInteriorShift U f) (h : S01.CylinderField) :
    S16.exteriorReader U (S16.addCylinder f h) = S16.exteriorReader U h := by
  have hle : win (points deletedPlane \ closure (points U)) ≤ deletedPlane := fun z hz => (interior_subset hz).1
  have hl : LocallyIntegrableOn f (points deletedPlane) := hf.1.continuous.locallyIntegrable.locallyIntegrableOn _
  unfold S16.exteriorReader S16.addCylinder
  rw [MoT.S03S2.rest_add hle, MoT.S03S2.rest_reg hle hl]
  refine MoT.S03S2.fext fun φ => ?_
  have h0 : regular (win (points deletedPlane \ closure (points U))) f φ = 0 := by
    rw [MoT.S03F4.regular_eval (hl.mono_set hle)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport f
    · have h1 : φ z = 0 := test_off φ fun h2 => (interior_subset h2).2 (subset_closure (hf.2.2 hz))
      simp [h1]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  change _ + regular _ f φ = _
  rw [h0]
  exact add_zero _

end CriticalFK.P354
