import CriticalFK.P65Sampling
import CriticalFK.P11Background

/-! A finite window of the sphere measure, normalized to area one. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P65
open ST2

theorem shift_zero (h : PlaneField) : shift h 0 = h := by
  ext φ
  rw [MoT.S03F1.shift_eval]
  simp

theorem subcritical_parameters {γ : ℝ} (hγ : Subcritical γ) :
    γ ∈ Ioo (0 : ℝ) 2 ∧ 0 < 4 - γ ^ 2 ∧ 4 - γ ^ 2 < 4 := by
  have h0 : 0 < γ := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).trans hγ.1
  exact ⟨⟨h0, hγ.2⟩, by nlinarith [hγ.2], by nlinarith⟩

def areaNormalize (γ : ℝ) (h : PlaneField) : PlaneField :=
  shift h (-(γ⁻¹ * Real.log (MoT.sphereArea γ h)))

theorem measurable_areaNormalize (γ : ℝ) : Measurable (areaNormalize γ) :=
  MoT.S04C3.meas_shift measurable_id
    ((measurable_const.mul (MoT.S04C3.meas_sphere γ).log).neg)

theorem sphereField_ae_of_sizes {γ : ℝ} (hγ : Subcritical γ)
    {R : PlaneField → Prop} (hR : MeasurableSet {h | R h})
    (h : ∀ A : ℝ, 0 < A → ∀ᵐ f ∂MoT.sphereAt γ (4 - γ ^ 2) A, R f) :
    ∀ᵐ f ∂MoT.sphereField γ (4 - γ ^ 2), R f := by
  obtain ⟨hg, hw, hw'⟩ := subcritical_parameters hγ
  obtain ⟨C, hC, hm, hd⟩ := MoT.GEN.sphereField_disintegration hg hw hw'
  rw [hd]
  apply P11.ae_bind_of_measurable
    (hm.mono_ac (withDensity_absolutelyContinuous _ _)) hR
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with A hA
  exact h A hA

theorem sphereField_regular {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ h ∂MoT.sphereField γ (4 - γ ^ 2),
      ∃ H : HMinusOne, localField (QGamma γ) H = h := by
  apply sphereField_ae_of_sizes hγ
    ((P11.measurable_localField _).measurableEmbedding
      (P11.localField_injective _)).measurableSet_range
  exact fun A _ => P11.sphere_round_regular γ (4 - γ ^ 2) A

/-- A Borel weight supported on areas in `[1,2]` removes the disintegration
density. The normalized weighted measure is exactly the area-one law. -/
theorem to_unit_area {γ : ℝ} (hγ : Subcritical γ) :
    ∃ w : ℝ → ℝ≥0∞, Measurable w ∧ (∀ A, w A ≠ ⊤) ∧
      ∀ Φ : PlaneField → ℝ≥0∞, Measurable Φ →
        ∫⁻ h, w (MoT.sphereArea γ h) * Φ (areaNormalize γ h)
            ∂MoT.sphereField γ (4 - γ ^ 2) =
          ∫⁻ h, Φ h ∂ordinarySphere γ := by
  obtain ⟨hg, hw, hw'⟩ := subcritical_parameters hγ
  obtain ⟨C, hC, hm, hd⟩ := MoT.GEN.sphereField_disintegration hg hw hw'
  let d : ℝ → ℝ≥0∞ := fun A =>
    ENNReal.ofReal (C * A ^ (-1 - 2 * MoT.coneDrift γ (4 - γ ^ 2) / γ))
  have hdm : Measurable d := by unfold d; fun_prop
  have hd0 (A : ℝ) (hA : 0 < A) : d A ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos hC (Real.rpow_pos_of_pos hA _))).ne'
  have hdt (A : ℝ) : d A ≠ ⊤ := ENNReal.ofReal_ne_top
  let w : ℝ → ℝ≥0∞ := (Icc (1 : ℝ) 2).indicator (fun A => (d A)⁻¹)
  have hwm : Measurable w := hdm.inv.indicator measurableSet_Icc
  have hwt (A : ℝ) : w A ≠ ⊤ := by
    by_cases hA : A ∈ Icc (1 : ℝ) 2
    · simp only [w, indicator_of_mem hA, ENNReal.inv_ne_top]
      exact hd0 A (zero_lt_one.trans_le hA.1)
    · simp only [w, indicator_of_notMem hA, ne_eq, ENNReal.zero_ne_top, not_false_eq_true]
  refine ⟨w, hwm, hwt, fun Φ hΦ => ?_⟩
  have hshift (c : ℝ) : Measurable (fun h : PlaneField => shift h c) :=
    MoT.S04C3.meas_shift measurable_id measurable_const
  have hf : Measurable (fun h : PlaneField =>
      w (MoT.sphereArea γ h) * Φ (areaNormalize γ h)) :=
    (hwm.comp (MoT.S04C3.meas_sphere γ)).mul (hΦ.comp (measurable_areaNormalize γ))
  have key (A : ℝ) (hA : 0 < A) :
      ∫⁻ h, w (MoT.sphereArea γ h) * Φ (areaNormalize γ h)
          ∂MoT.sphereAt γ (4 - γ ^ 2) A = w A * ∫⁻ h, Φ h ∂ordinarySphere γ := by
    have he : (fun h => w (MoT.sphereArea γ h) * Φ (areaNormalize γ h)) =ᵐ[
        MoT.sphereAt γ (4 - γ ^ 2) A]
        fun h => w A * Φ (shift h (-(γ⁻¹ * Real.log A))) := by
      filter_upwards [(MoT.GEN.sphereAt_spec hg hw hw' hA).2] with h hh
      simp only [areaNormalize, hh]
    have m2 : Measurable (fun h : PlaneField => Φ (shift h (-(γ⁻¹ * Real.log A)))) :=
      hΦ.comp (hshift _)
    rw [lintegral_congr_ae he, lintegral_const_mul' _ _ (hwt A),
      (MoT.S04C3.sphere hg hw).2.2.2.2 A hA, lintegral_map m2 (hshift _)]
    congr 1
    apply lintegral_congr
    intro h
    rw [MoT.S04C3.shift_shift, add_neg_cancel, shift_zero]
  rw [hd, Measure.lintegral_bind
    (hm.mono_ac (withDensity_absolutelyContinuous _ _)) hf.aemeasurable]
  have hac := withDensity_absolutelyContinuous (volume.restrict (Ioi (0 : ℝ))) d
  rw [lintegral_congr_ae (hac.ae_le
      ((ae_restrict_mem measurableSet_Ioi).mono fun A hA => key A hA)),
    lintegral_mul_const _ hwm]
  have hmass : ∫⁻ A, w A ∂(volume.restrict (Ioi (0 : ℝ))).withDensity d = 1 := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hdm hwm,
      ← lintegral_indicator measurableSet_Ioi]
    have he : (Ioi (0 : ℝ)).indicator (fun A => d A * w A) =
        (Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext A
      by_cases hA : A ∈ Icc (1 : ℝ) 2
      · have hA0 : A ∈ Ioi (0 : ℝ) := zero_lt_one.trans_le hA.1
        simp only [w, indicator_of_mem hA0, indicator_of_mem hA]
        exact ENNReal.mul_inv_cancel (hd0 A hA0) (hdt A)
      · by_cases hA0 : A ∈ Ioi (0 : ℝ) <;> simp [w, hA, hA0]
    change ∫⁻ A, (Ioi (0 : ℝ)).indicator (fun A => d A * w A) A = 1
    rw [he, lintegral_indicator measurableSet_Icc, lintegral_one,
      Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  rw [hmass, one_mul]

end CriticalFK.P65
