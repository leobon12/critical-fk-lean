import CriticalFK.S16DefsGaussianSamplers
import MoT.Pf.S17_N17Wf
import MoT.S04L1

/-! P35: the norm of three-dimensional Brownian motion from a point at distance `r > 0`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P35
open MoT MoT.Pf.S17_N17W MoT.Pf.S01_E2

abbrev V3 : Measure (Fin 3 → HalfPath) := Measure.pi fun _ => MoT.wiener

/-- The full path of the norm from the vector `v`. -/
def fullPath (v : Fin 3 → ℝ) (w : Fin 3 → HalfPath) : HalfPath :=
  ⟨fun t => nrm fun i => v i + w i t, by
    unfold nrm
    exact continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => continuous_const.add (w i).continuous))⟩

theorem measurable_fullPath2 : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → HalfPath) => fullPath p.1 p.2 := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have h (i : Fin 3) : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → HalfPath) => p.1 i + p.2 i t := by
    have h1 : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → HalfPath) => p.1 i := (measurable_pi_apply i).comp measurable_fst
    have h2 : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → HalfPath) => p.2 i := (measurable_pi_apply i).comp measurable_snd
    exact h1.add ((continuous_eval_const t).measurable.comp h2)
  have h' : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → HalfPath) => fun i => p.1 i + p.2 i t := measurable_pi_iff.2 h
  change Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → HalfPath) => nrm fun i => p.1 i + p.2 i t
  exact measurable_nrm.comp h'

theorem measurable_fullPath (v : Fin 3 → ℝ) : Measurable (fullPath v) := by
  have h : Measurable fun w : Fin 3 → HalfPath => ((v, w) : (Fin 3 → ℝ) × (Fin 3 → HalfPath)) := measurable_prodMk_left
  have h2 := measurable_fullPath2.comp h
  exact h2

theorem stop_fullPath (v : Fin 3 → ℝ) (ℓ : ℝ≥0) (w : Fin 3 → HalfPath) :
    S04L1.stopPath ℓ (fullPath v w) = nrmPath v ℓ w := rfl

/-- The vector of length `|r|` in the first direction. -/
def axis (r : ℝ) : Fin 3 → ℝ := fun i => if i = 0 then r else 0

theorem nrm_axis {r : ℝ} (hr : 0 ≤ r) : nrm (axis r) = r := by
  rw [nrm_eq]; simp [axis, Real.sqrt_sq hr]

theorem axis_ne {r : ℝ} (hr : 0 < r) : axis r ≠ 0 := fun h => by
  have := congrFun h 0; simp [axis] at this; exact hr.ne' this

/-- The density formula: up to the time `ℓ` the norm is Brownian motion from `r`, with the density `(value at ℓ)/r` on `{≥ 0}`. -/
theorem lintegral_stop_fullPath {v : Fin 3 → ℝ} (hv : v ≠ 0) (ℓ : ℝ≥0) {G : HalfPath → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ w, G (S04L1.stopPath ℓ (fullPath v w)) ∂V3 =
      ∫⁻ b, dens (nrm v) ℓ b * G (S04L1.stopPath ℓ (S04L1.lin 1 0 (nrm v) b)) ∂MoT.wiener := by
  have h := congrArg (fun μ : Measure HalfPath => ∫⁻ x, G x ∂μ) (bessel v hv ℓ)
  beta_reduce at h
  have h3 := lintegral_withDensity_eq_lintegral_mul MoT.wiener (meas_dens (nrm v) ℓ)
    (g := fun b => G (radPath (nrm v) ℓ b)) (hG.comp (meas_radPath _ ℓ))
  rw [lintegral_map hG (meas_nrmPath v ℓ), lintegral_map hG (meas_radPath _ ℓ), h3] at h
  refine h.trans (lintegral_congr fun b => ?_)
  have : radPath (nrm v) ℓ b = S04L1.stopPath ℓ (S04L1.lin 1 0 (nrm v) b) := by
    ext t; simp [radPath, S04L1.stopPath, S04L1.lin]
  simp only [Pi.mul_apply, this]

/-- Two laws on the path space agree when the stopped paths have the same laws. -/
theorem ext_of_stop {μ ν : Measure HalfPath} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (ℓ : ℝ≥0) (A : Set HalfPath), MeasurableSet A →
      μ {w | S04L1.stopPath ℓ w ∈ A} = ν {w | S04L1.stopPath ℓ w ∈ A}) : μ = ν := by
  refine S04L1.ext_of_fdd fun n t _ _ => ?_
  have hm : Measurable fun (w : HalfPath) (i : Fin (n + 1)) => w (t i) := measurable_pi_iff.2 fun i => meas_eval _
  ext A hA
  rw [Measure.map_apply hm hA, Measure.map_apply hm hA]
  set ℓ := Finset.univ.sup t
  have key := h ℓ _ (hm hA)
  have e : {w : HalfPath | S04L1.stopPath ℓ w ∈ (fun (w : HalfPath) (i : Fin (n + 1)) => w (t i)) ⁻¹' A} =
      (fun (w : HalfPath) (i : Fin (n + 1)) => w (t i)) ⁻¹' A := by
    ext w
    have : (fun i => S04L1.stopPath ℓ w (t i)) = fun i => w (t i) := funext fun i => by
      change w (min (t i) ℓ) = w (t i)
      rw [min_eq_left (show t i ≤ ℓ from Finset.le_sup (f := t) (Finset.mem_univ i))]
    change (fun i => S04L1.stopPath ℓ w (t i)) ∈ A ↔ _
    rw [this]; rfl
  rwa [e] at key

instance (v : Fin 3 → ℝ) : IsProbabilityMeasure (V3.map (fullPath v)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_fullPath v).aemeasurable).2 inferInstance

/-- The law depends only on the distance of the starting point. -/
theorem map_fullPath_congr {v v' : Fin 3 → ℝ} (hv : v ≠ 0) (hn : nrm v = nrm v') :
    V3.map (fullPath v) = V3.map (fullPath v') := by
  have hv' : v' ≠ 0 := fun h => hv (by
    have h0 : nrm v = 0 := by rw [hn, h]; simp [nrm]
    have : WithLp.toLp 2 v = (0 : EuclideanSpace ℝ (Fin 3)) := norm_eq_zero.1 h0
    exact (WithLp.toLp_eq_zero 2).1 this)
  refine ext_of_stop fun ℓ A hA => ?_
  have hs : MeasurableSet {w : HalfPath | S04L1.stopPath ℓ w ∈ A} := S04L1.measurable_stopPath ℓ hA
  have hi : Measurable (A.indicator (1 : HalfPath → ℝ≥0∞)) := measurable_one.indicator hA
  have e (u : Fin 3 → ℝ) : V3.map (fullPath u) {w | S04L1.stopPath ℓ w ∈ A} =
      ∫⁻ w, A.indicator 1 (S04L1.stopPath ℓ (fullPath u w)) ∂V3 := by
    rw [Measure.map_apply (measurable_fullPath u) hs, ← lintegral_indicator_one (measurable_fullPath u hs)]
    rfl
  rw [e v, e v', lintegral_stop_fullPath hv ℓ hi, lintegral_stop_fullPath hv' ℓ hi, hn]

end CriticalFK.P35
