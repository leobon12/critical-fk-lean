import CriticalFK.P35Barrier
import MoT.Pf.S24_N7
import MoT.S04B2

/-! P35: Brownian motion from a Lebesgue point on a finite interval and the Brownian bridge between two Lebesgue points
have the same null sets. The bridge does not feel a linear drift, and the drift moves the end point. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P35
open MoT MoT.S04L1 MoT.Pf.S24_N7

/-- Affine changes of a real variable keep the null sets. -/
theorem ae_affine_of {p : ℝ → Prop} {a : ℝ} (ha : a ≠ 0) (c : ℝ) (h : ∀ᵐ y : ℝ, p y) : ∀ᵐ θ : ℝ, p (c + θ * a) := by
  have h1 : Measure.QuasiMeasurePreserving (fun θ : ℝ => θ * a) volume volume := by
    refine ⟨measurable_id.mul_const a, ?_⟩
    rw [Real.map_volume_mul_right ha]
    exact Measure.smul_absolutelyContinuous
  exact ((measurePreserving_add_left (volume : Measure ℝ) c).quasiMeasurePreserving.comp h1).ae h

theorem ae_affine {p : ℝ → Prop} {a : ℝ} (ha : a ≠ 0) (c : ℝ) : (∀ᵐ θ : ℝ, p (c + θ * a)) ↔ ∀ᵐ y : ℝ, p y := by
  refine ⟨fun h => ?_, ae_affine_of ha c⟩
  have h2 := ae_affine_of (p := fun θ => p (c + θ * a)) (inv_ne_zero ha) (-(c * a⁻¹)) h
  filter_upwards [h2] with y hy
  have e : c + (-(c * a⁻¹) + y * a⁻¹) * a = y := by field_simp; ring
  rwa [e] at hy

/-- The path `x + w`. -/
def up (x : ℝ) (w : HalfPath) : HalfPath := ⟨fun t => x + w t, by fun_prop⟩

theorem measurable_up2 : Measurable fun p : ℝ × HalfPath => up p.1 p.2 :=
  ContinuousMap.measurable_iff_eval.2 fun t => measurable_fst.add ((measurable_eval t).comp measurable_snd)

theorem mp_neg1 : MeasurePreserving (fun w : HalfPath => -w) MoT.wiener MoT.wiener := by
  have := MoT.S04B2.mp_neg
  rwa [← wiener_eq] at this

theorem ae_refl_iff (x : ℝ) {p : HalfPath → Prop} :
    (∀ᵐ w ∂MoT.wiener, p (refl x w)) ↔ ∀ᵐ w ∂MoT.wiener, p (up x w) := by
  have e1 (w : HalfPath) : refl x (-w) = up x w := by ext t; change x - -(w t) = x + w t; ring
  have e2 (w : HalfPath) : up x (-w) = refl x w := by ext t; change x + -(w t) = x - w t; ring
  constructor
  · intro h
    have := mp_neg1.quasiMeasurePreserving.ae h
    simpa only [e1] using this
  · intro h
    have := mp_neg1.quasiMeasurePreserving.ae h
    simpa only [e2] using this

/-- The bridge from `x` to `y` on `[0,T]`. -/
def brid (T : ℝ≥0) (x y : ℝ) (w : HalfPath) : HalfPath :=
  ⟨fun t => (1 - (t : ℝ) / T) * x + (t : ℝ) / T * y + w t - (t : ℝ) / T * w T, by fun_prop⟩

theorem measurable_brid (T : ℝ≥0) : Measurable fun q : (ℝ × HalfPath) × ℝ => brid T q.1.1 q.2 q.1.2 := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have h (s : ℝ≥0) : Measurable fun q : (ℝ × HalfPath) × ℝ => q.1.2 s := (measurable_eval s).comp measurable_fst.snd
  change Measurable fun q : (ℝ × HalfPath) × ℝ =>
    (1 - (t : ℝ) / T) * q.1.1 + (t : ℝ) / T * q.2 + q.1.2 t - (t : ℝ) / T * q.1.2 T
  exact (((measurable_fst.fst.const_mul _).add (measurable_snd.const_mul _)).add (h t)).sub ((h T).const_mul _)

theorem brid_zero (T : ℝ≥0) (x y : ℝ) {w : HalfPath} (hw : w 0 = 0) : brid T x y w 0 = x := by
  change (1 - ((0 : ℝ≥0) : ℝ) / T) * x + ((0 : ℝ≥0) : ℝ) / T * y + w 0 - ((0 : ℝ≥0) : ℝ) / T * w T = x
  rw [hw]; simp

theorem brid_end {T : ℝ≥0} (hT : 0 < T) (x y : ℝ) (w : HalfPath) : brid T x y w T = y := by
  change (1 - (T : ℝ) / T) * x + (T : ℝ) / T * y + w T - (T : ℝ) / T * w T = y
  have : (T : ℝ) ≠ 0 := (NNReal.coe_pos.2 hT).ne'
  rw [div_self this]; ring

/-- One drift does not change the null sets. -/
theorem ae_drift_iff (θ : ℝ) (T : ℝ≥0) {A : Set HalfPath} (hA : MeasurableSet A) :
    (∀ᵐ w ∂MoT.wiener, w ∈ A) ↔ ∀ᵐ w ∂MoT.wiener, addDrift θ T w ∈ A := by
  have h1 : (∀ᵐ w ∂MoT.wiener, addDrift θ T w ∈ A) ↔ ∀ᵐ w ∂MoT.wiener.map (addDrift θ T), w ∈ A :=
    (ae_map_iff (meas_addDrift θ T).aemeasurable hA).symm
  rw [h1, ← wiener_tilt, ae_withDensity_iff (MoT.Pf.S24_N7.meas_dens θ T)]
  refine ⟨fun h => h.mono fun w hw _ => hw, fun h => h.mono fun w hw => hw ?_⟩
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

theorem bridge_class {T : ℝ≥0} (hT : 0 < T) {M : Set HalfPath} (hM : MeasurableSet M)
    (hloc : ∀ w, stopPath T w ∈ M ↔ w ∈ M) :
    (∀ᵐ x : ℝ, ∀ᵐ w ∂MoT.wiener, up x w ∈ M) ↔ ∀ᵐ p : ℝ × ℝ, ∀ᵐ w ∂MoT.wiener, brid T p.1 p.2 w ∈ M := by
  have hT0 : (T : ℝ) ≠ 0 := (NNReal.coe_pos.2 hT).ne'
  set lebW := (volume : Measure ℝ).prod MoT.wiener with hlebW
  have mU : Measurable fun q : (ℝ × HalfPath) × ℝ => up q.1.1 (addDrift q.2 T q.1.2) := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    have h (s : ℝ≥0) : Measurable fun q : (ℝ × HalfPath) × ℝ => q.1.2 s := (measurable_eval s).comp measurable_fst.snd
    change Measurable fun q : (ℝ × HalfPath) × ℝ => q.1.1 + (q.1.2 t + q.2 * min (t : ℝ) T)
    exact measurable_fst.fst.add ((h t).add (measurable_snd.mul_const _))
  have mU0 (θ : ℝ) : Measurable fun q : ℝ × HalfPath => up q.1 (addDrift θ T q.2) :=
    mU.comp (measurable_id.prodMk measurable_const)
  have a1 : (∀ᵐ x : ℝ, ∀ᵐ w ∂MoT.wiener, up x w ∈ M) ↔ ∀ᵐ q ∂lebW, up q.1 q.2 ∈ M :=
    (Measure.ae_prod_iff_ae_ae (p := fun q : ℝ × HalfPath => up q.1 q.2 ∈ M) (measurable_up2 hM)).symm
  have a2 (θ : ℝ) : (∀ᵐ q ∂lebW, up q.1 q.2 ∈ M) ↔ ∀ᵐ q ∂lebW, up q.1 (addDrift θ T q.2) ∈ M := by
    rw [← a1, Measure.ae_prod_iff_ae_ae (p := fun q : ℝ × HalfPath => up q.1 (addDrift θ T q.2) ∈ M) (mU0 θ hM)]
    refine eventually_congr (ae_of_all _ fun x => ?_)
    exact ae_drift_iff θ T (A := {w | up x w ∈ M}) ((measurable_up2.comp measurable_prodMk_left) hM)
  have a3 : (∀ᵐ q ∂lebW, up q.1 q.2 ∈ M) ↔ ∀ᵐ q ∂lebW, ∀ᵐ θ : ℝ, up q.1 (addDrift θ T q.2) ∈ M := by
    have hc := Measure.ae_ae_comm (μ := lebW) (ν := (volume : Measure ℝ))
      (p := fun (q : ℝ × HalfPath) (θ : ℝ) => up q.1 (addDrift θ T q.2) ∈ M) (mU hM)
    rw [hc]
    constructor
    · exact fun h => ae_of_all _ fun θ => (a2 θ).1 h
    · intro h
      obtain ⟨θ, hθ⟩ := h.exists
      exact (a2 θ).2 hθ
  have a4 : ∀ q : ℝ × HalfPath, (∀ᵐ θ : ℝ, up q.1 (addDrift θ T q.2) ∈ M) ↔ ∀ᵐ y : ℝ, brid T q.1 y q.2 ∈ M := by
    intro q
    rw [← ae_affine (p := fun y => brid T q.1 y q.2 ∈ M) hT0 (q.1 + q.2 T)]
    refine eventually_congr (ae_of_all _ fun θ => ?_)
    rw [← hloc (up q.1 (addDrift θ T q.2)), ← hloc (brid T _ _ _)]
    have e : stopPath T (up q.1 (addDrift θ T q.2)) = stopPath T (brid T q.1 (q.1 + q.2 T + θ * T) q.2) := by
      ext t
      set s := min t T with hs
      have hsT : (s : ℝ) ≤ T := NNReal.coe_le_coe.2 (min_le_right _ _)
      change q.1 + (q.2 s + θ * min (s : ℝ) T) =
        (1 - (s : ℝ) / T) * q.1 + (s : ℝ) / T * (q.1 + q.2 T + θ * T) + q.2 s - (s : ℝ) / T * q.2 T
      rw [min_eq_left hsT]
      field_simp; ring
    rw [e]
  rw [a1, a3]
  simp only [a4]
  have mB := measurable_brid T
  rw [← Measure.ae_prod_iff_ae_ae (p := fun q : (ℝ × HalfPath) × ℝ => brid T q.1.1 q.2 q.1.2 ∈ M) (mB hM)]
  have hperm : MeasurePreserving (fun q : (ℝ × ℝ) × HalfPath => ((q.1.1, q.2), q.1.2))
      (((volume : Measure ℝ).prod volume).prod MoT.wiener) (lebW.prod volume) :=
    ((measurePreserving_prodAssoc volume MoT.wiener volume).symm _).comp
      (((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc volume volume MoT.wiener))
  have a5 : (∀ᵐ q ∂lebW.prod (volume : Measure ℝ), brid T q.1.1 q.2 q.1.2 ∈ M) ↔
      ∀ᵐ q ∂((volume : Measure ℝ).prod volume).prod MoT.wiener, brid T q.1.1 q.1.2 q.2 ∈ M := by
    rw [← hperm.map_eq, ae_map_iff hperm.measurable.aemeasurable (mB hM)]
  rw [a5]
  exact Measure.ae_prod_iff_ae_ae (p := fun q : (ℝ × ℝ) × HalfPath => brid T q.1.1 q.1.2 q.2 ∈ M)
    ((mB.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)) hM)

end CriticalFK.P35
