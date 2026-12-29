import CriticalFK.P44CouplingPaths
import MoT.S04L1A
import IGBlueprint.Lib.BesselHit

/-! P772: Brownian scaling of the shape sample and of its radial path. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P772
open S01

/-! ## Brownian scaling of the sample -/

/-- The path `t ↦ p w(p⁻² t)`. -/
def scl (p : ℝ) (w : MoT.HalfPath) : MoT.HalfPath :=
  ⟨fun t => p * w ((p ^ 2)⁻¹.toNNReal * t), by fun_prop⟩

theorem measurable_scl (p : ℝ) : Measurable (scl p) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => (ContinuousMap.measurable_eval _).const_mul p

theorem scl_preserving {p : ℝ} (hp : 0 < p) : MeasurePreserving (scl p) wiener wiener := by
  refine ⟨measurable_scl p, ?_⟩
  have : IsProbabilityMeasure (wiener.map (scl p)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_scl p).aemeasurable).2 inferInstance
  refine S04L1.ext_of_preBrownian ?_ isWiener_wiener.toIsPreBrownianReal
  have hl : 0 < (p ^ 2)⁻¹.toNNReal := Real.toNNReal_pos.2 (by positivity)
  have hs := Lib.BesselHit.isPreBrownianReal_scaleBM isWiener_wiener.toIsPreBrownianReal hl
  have he : Lib.BesselHit.scaleBM (p ^ 2)⁻¹.toNNReal (fun t (b : MoT.HalfPath) => b t) =
      fun t w => scl p w t := by
    funext t w
    change (√(((p ^ 2)⁻¹.toNNReal : ℝ≥0) : ℝ))⁻¹ * w _ = p * w _
    rw [Real.coe_toNNReal _ (by positivity), Real.sqrt_inv, Real.sqrt_sq hp.le, inv_inv]
  rw [he] at hs
  refine ⟨fun I => ⟨?_, ?_⟩⟩
  · exact (measurable_pi_iff.2 fun i => ContinuousMap.measurable_eval _).aemeasurable
  · have hr : Measurable fun b : MoT.HalfPath => I.restrict fun t => b t :=
      measurable_pi_iff.2 fun i => ContinuousMap.measurable_eval _
    rw [← (hs.hasLaw I).map_eq]
    exact Measure.map_map hr (measurable_scl p)

/-- Scaling of the six radial coordinates; the lateral field stays. -/
def sclShape (p : ℝ) (ω : ShapeSample) : ShapeSample :=
  (fun i => scl p (ω.1 i), fun i => scl p (ω.2.1 i), ω.2.2)

theorem sclShape_preserving {p : ℝ} (hp : 0 < p) :
    MeasurePreserving (sclShape p) shapeLaw shapeLaw := by
  have hv : MeasurePreserving (fun (v : VectorPath) i => scl p (v i)) vectorWiener vectorWiener :=
    measurePreserving_pi _ _ fun _ => scl_preserving hp
  exact hv.prod (hv.prod (MeasurePreserving.id lateralLaw))

theorem condPos_scl {p : ℝ} (hp : 0 < p) (v : VectorPath) (t : ℝ≥0) :
    condPos 1 0 (fun i => scl p (v i)) t = p * condPos 1 0 v ((p ^ 2)⁻¹.toNNReal * t) := by
  have h (i : Fin 3) : scl p (v i) t = p * v i ((p ^ 2)⁻¹.toNNReal * t) := rfl
  unfold condPos
  simp only [h, Real.sqrt_one, one_mul, zero_mul, add_zero]
  rw [show p * √(v 0 ((p ^ 2)⁻¹.toNNReal * t) ^ 2 + v 1 ((p ^ 2)⁻¹.toNNReal * t) ^ 2 +
      v 2 ((p ^ 2)⁻¹.toNNReal * t) ^ 2) = √(p ^ 2) * _ by rw [Real.sqrt_sq hp.le],
    ← Real.sqrt_mul (sq_nonneg p)]
  congr 1
  ring

/-- Bessel scaling, for every sample. -/
theorem radial_scl {p : ℝ} (hp : 0 < p) (ω : ShapeSample) (s : ℝ) :
    radialDeficit 0 (sclShape p ω) (p ^ 2 * s) = p * radialDeficit 0 ω s := by
  have h2 : 0 < p ^ 2 := by positivity
  have ht (r : ℝ) : (p ^ 2)⁻¹.toNNReal * (p ^ 2 * r).toNNReal = r.toNNReal := by
    rw [← Real.toNNReal_mul (by positivity), inv_mul_cancel_left₀ h2.ne']
  unfold radialDeficit
  simp only [mul_nonneg_iff_of_pos_left h2]
  split_ifs
  · exact (condPos_scl hp ω.1 _).trans (by rw [ht])
  · refine (condPos_scl hp ω.2.1 _).trans ?_
    rw [← mul_neg, ht]

end CriticalFK.P772
