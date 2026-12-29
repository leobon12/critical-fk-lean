import CriticalFK.P617Plan
import CriticalFK.P796Law
import CriticalFK.P796Scale

/-! P796: the weighted perimeter law of the sphere cut is homogeneous (`P617.Gap7`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P796
open S49

theorem good_record {r : Rec deletedPlane}
    (H : LoopHole deletedPlane pole r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core) :
    0 < plen r.core ∧ plen r.rim.core = plen r.core := by
  refine ⟨ENNReal.toReal_pos H.finite.1.1.ne' H.finite.1.2.1.ne, ?_⟩
  exact congrArg ENNReal.toReal
    (H.match_len 0 (by simp [P617.sphere_rim_zero H, radius])).1

theorem shiftRec_sides {r : Rec deletedPlane}
    (H : LoopHole deletedPlane pole r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core) (c : ℝ) :
    (shiftRec c r).rim.core = (shift r.rim.core.1 c, r.rim.core.2) ∧
      (shiftRec c r).core = (shift r.core.1 c, r.core.2) := by
  have hn : ‖r.rim.1‖ ≤ radius 0 := by simp [P617.sphere_rim_zero H, radius]
  exact ⟨Prod.ext (ite_eq_left hn) rfl, rfl⟩

theorem perimeterMix_apply {J : Measure (Rec deletedPlane)}
    (hgood : ∀ᵐ r ∂J, 0 < plen r.core ∧ plen r.rim.core = plen r.core)
    {A : Set ℝ} (hA : MeasurableSet A) : P617.perimeterMix J A = pairMass J A := by
  have hm : Measurable fun r : Rec deletedPlane => plen r.core :=
    measurable_plen.comp measurable_core
  change ((J.withDensity P617.cutWeight).map fun r => plen r.core) A = _
  rw [Measure.map_apply hm hA, withDensity_apply _ (hm hA), ← lintegral_indicator (hm hA)]
  apply lintegral_congr_ae
  filter_upwards [hgood] with r hr
  have hw : P617.cutWeight r = weight r.rim.core * weight r.core := by
    have hp : 0 < plen r.rim.core := by rw [hr.2]; exact hr.1
    rw [P617.cutWeight, weight_eq (I := r.rim.core) hp, weight_eq (I := r.core) hr.1]
  by_cases h : plen r.core ∈ A
  · rw [indicator_of_mem (show r ∈ (fun r : Rec deletedPlane => plen r.core) ⁻¹' A from h),
      ind, indicator_of_mem h, one_mul, hw]
  · rw [indicator_of_notMem (show r ∉ (fun r : Rec deletedPlane => plen r.core) ⁻¹' A from h),
      ind, indicator_of_notMem h, zero_mul]

theorem Gap7_of : P617.Gap7 := by
  intro hI _ hM hG hE J H hF s hs
  have hgood : ∀ᵐ r ∂J, 0 < plen r.core ∧ plen r.rim.core = plen r.core :=
    H.valid.mono fun _ hr => good_record hr
  have ms : Measurable fun l : ℝ => s * l := measurable_id.const_mul s
  ext A hA
  rw [Measure.map_apply ms hA, Measure.smul_apply, smul_eq_mul,
    perimeterMix_apply hgood hA, perimeterMix_apply hgood (ms hA),
    pairMass_scale hI hM hG H hF hgood hs (measurable_shiftRec _)
      (sphereCut_shift hE H (Real.log s))
      (H.valid.mono fun _ hr => shiftRec_sides hr _) hA, ← mul_assoc]
  have h0 : ENNReal.ofReal (s ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h4 : ENNReal.ofReal (s ^ 4) = ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (s ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have h1 : ENNReal.ofReal (s ^ 4) *
      ((ENNReal.ofReal (s ^ 2))⁻¹ * (ENNReal.ofReal (s ^ 2))⁻¹) = 1 := by
    rw [h4, mul_mul_mul_comm, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]
  rw [h1, one_mul]

#print axioms Gap7_of
end CriticalFK.P796
