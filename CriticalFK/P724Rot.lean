import CriticalFK.P723Scale
import CriticalFK.P612CircleCovariance
import CriticalFK.P38RoundDisks
import CriticalFK.P626PlanDefs

/-! P724, part 7b: the nested law of round disks under multiplication by a constant. (As in P723Rot; kept
here so that this proof does not wait for that file.) -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open SupercriticalConformalCovariance
open scoped ENNReal Classical
namespace CriticalFK.P724
open S49 ST3 P626
open P723 (mulS mulS_pt mulS_pole)

theorem mul_bijection {c : ℂ} (hc : c ≠ 0) (r : ℝ) :
    IsConformalBijection (fun z : ℂ => c * z) (P38.roundWindow r) (P38.roundWindow (‖c‖ * r)) := by
  have hp : 0 < ‖c‖ := norm_pos_iff.2 hc
  refine ⟨(differentiable_id.const_mul c).differentiableOn, ?_, ?_, ?_⟩
  · intro z hz
    change c * z ∈ Metric.ball 0 (‖c‖ * r)
    change z ∈ Metric.ball 0 r at hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul]
    exact mul_lt_mul_of_pos_left hz hp
  · exact (mul_right_injective₀ hc).injOn
  · intro z hz
    change z ∈ Metric.ball 0 (‖c‖ * r) at hz
    refine ⟨c⁻¹ * z, ?_, mul_inv_cancel_left₀ hc z⟩
    change c⁻¹ * z ∈ Metric.ball 0 r
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_inv, inv_mul_lt_iff₀ hp]
    exact hz

theorem mul_uniformization {c : ℂ} (hc : c ≠ 0) {r : ℝ} (hr : 0 < r) :
    IsUniformization (mulS c hc) (onSphere (P38.roundWindow r))
      (onSphere (P38.roundWindow (‖c‖ * r))) := by
  have he : (fun x : Sph => atInfinity (fun z : ℂ => c * z) x) = mulS c hc := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact (mulS_pt (hc := hc) z).symm
  rw [← he]
  exact P38.sphereUniformization_of_plane (P38.isRegion_roundWindow hr) (mul_bijection hc r)

theorem nested_mul (hN : S43.NestedDisk) {c : ℂ} (hc : c ≠ 0) {r : ℝ} (hr : 0 < r)
    {ν : ProbabilityMeasure LoopCollection} (hν : S43.IsNestedCLE4In (S43.disk r) ν) :
    S43.IsNestedCLE4In (S43.disk (‖c‖ * r)) (ν.map (mapCollection (mulS c hc))) :=
  hN.2 _ _ (P38.roundWindow_boundedDisk hr)
    (P38.roundWindow_boundedDisk (mul_pos (norm_pos_iff.2 hc) hr)) _ (mul_uniformization hc hr) ν hν

theorem nest_spec (hN : S43.NestedDisk) : S43.IsNestedCLE4In (S43.disk 1) nestP :=
  Classical.epsilon_spec (hN.1 _ (P38.roundWindow_boundedDisk one_pos)).exists

theorem disk_law_mul (hN : S43.NestedDisk) {c : ℂ} (hc : c ≠ 0) {r : ℝ} (hr : 0 < r)
    (hcr : ‖c‖ * r = 1) {ν : ProbabilityMeasure LoopCollection}
    (hν : S43.IsNestedCLE4In (S43.disk r) ν) :
    MeasurePreserving (mapCollection (mulS c hc)) (ν : Measure LoopCollection) nest := by
  have h := nested_mul hN hc hr hν
  rw [hcr] at h
  exact ⟨(mapCollection_continuous _).measurable,
    congrArg (fun m : ProbabilityMeasure LoopCollection => (m : Measure LoopCollection))
      (P38.s43_disk_law_unique h (nest_spec hN))⟩

/-! ## Rotations -/

def turnC (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)
theorem turnC_norm (θ : ℝ) : ‖turnC θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
theorem turnC_ne (θ : ℝ) : turnC θ ≠ 0 := Complex.exp_ne_zero _
def turnL (θ : ℝ) : LoopCollection → LoopCollection := mapCollection (mulS (turnC θ) (turnC_ne θ))

theorem turnBy_eq (θ : ℝ) (h : PField) : turnBy 2 θ h = chg 2 pWin (fun u => turnC θ * u) h := rfl

theorem turnL_law (hN : S43.NestedDisk) (θ : ℝ) : MeasurePreserving (turnL θ) nest nest :=
  disk_law_mul hN (turnC_ne θ) one_pos (by rw [turnC_norm, one_mul]) (nest_spec hN)

end CriticalFK.P724
