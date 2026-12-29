import CriticalFK.P35Tail

/-! P35: the Markov property of the radial path at a fixed time, together with the density formula up to this time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P35
open MoT MoT.S04L1 MoT.Pf.S17_N17W MoT.Pf.S01_E2

theorem axis_measurable : Measurable axis := measurable_pi_iff.2 fun i => by
  unfold axis; split_ifs
  · exact measurable_id
  · exact measurable_const

theorem nrm_nonneg' (v : Fin 3 → ℝ) : 0 ≤ nrm v := norm_nonneg _

theorem nrm_eq_zero {v : Fin 3 → ℝ} (h : nrm v = 0) : v = 0 := by
  have : WithLp.toLp 2 v = (0 : EuclideanSpace ℝ (Fin 3)) := norm_eq_zero.1 h
  exact (WithLp.toLp_eq_zero 2).1 this

/-- The end point at the time `T` is not zero. -/
theorem ae_end_ne {v : Fin 3 → ℝ} (hv : v ≠ 0) (T : ℝ≥0) : ∀ᵐ w ∂V3, (fun i => v i + w i T) ≠ 0 := by
  have hs : MeasurableSet {x : HalfPath | x T = 0} := measurable_eval T (measurableSet_singleton 0)
  have hG : Measurable ({x : HalfPath | x T = 0}.indicator (1 : HalfPath → ℝ≥0∞)) := measurable_one.indicator hs
  have h := lintegral_stop_fullPath hv T hG
  have h0 : ∫⁻ b, dens (nrm v) T b * {x : HalfPath | x T = 0}.indicator 1 (stopPath T (lin 1 0 (nrm v) b)) ∂MoT.wiener = 0 := by
    refine (lintegral_congr fun b => ?_).trans lintegral_zero
    by_cases hb : stopPath T (lin 1 0 (nrm v) b) ∈ {x : HalfPath | x T = 0}
    · have h1 : nrm v + √1 * b (min T T) + 0 * ((min T T : ℝ≥0) : ℝ) = 0 := hb
      rw [min_self, Real.sqrt_one, one_mul, zero_mul, add_zero] at h1
      have : dens (nrm v) T b = 0 := by
        unfold dens; rw [h1, zero_div, ENNReal.ofReal_zero, ite_self]
      rw [this, zero_mul]
    · rw [indicator_of_notMem hb, mul_zero]
  rw [h0] at h
  have hm : Measurable fun w => {x : HalfPath | x T = 0}.indicator (1 : HalfPath → ℝ≥0∞) (stopPath T (fullPath v w)) :=
    hG.comp ((measurable_stopPath T).comp (measurable_fullPath v))
  filter_upwards [(lintegral_eq_zero_iff hm).1 h] with w hw h1
  have h2 : stopPath T (fullPath v w) ∈ {x : HalfPath | x T = 0} := by
    change nrm (fun i => v i + w i (min T T)) = 0
    rw [min_self, h1]; simp [MoT.Pf.S01_E2.nrm]
  change {x : HalfPath | x T = 0}.indicator (1 : HalfPath → ℝ≥0∞) (stopPath T (fullPath v w)) = 0 at hw
  rw [indicator_of_mem h2] at hw
  exact one_ne_zero hw

theorem lintegral_fullPath_congr {v v' : Fin 3 → ℝ} (hv : v ≠ 0) (hn : nrm v = nrm v') {F : HalfPath → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (fullPath v w) ∂V3 = ∫⁻ w, F (fullPath v' w) ∂V3 := by
  rw [← lintegral_map hF (measurable_fullPath v), map_fullPath_congr hv hn, lintegral_map hF (measurable_fullPath v')]

theorem lintegral_stop_shift (T : ℝ≥0) {Θ : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) → ℝ≥0∞} (mΘ : Measurable Θ) :
    ∫⁻ w, Θ (stop3 T w, shift3 T w) ∂V3 = ∫⁻ w, ∫⁻ w', Θ (stop3 T w, w') ∂V3 ∂V3 := by
  have ms : Measurable fun w : Fin 3 → HalfPath => (stop3 T w, shift3 T w) := (meas_stop3 T).prodMk (meas_shift3 T)
  have hl : V3.map (fun w => (stop3 T w, shift3 T w)) = (V3.map (stop3 T)).prod V3 := law_stop_shift T
  have h1 : ∫⁻ p, Θ p ∂V3.map (fun w => (stop3 T w, shift3 T w)) = ∫⁻ w, Θ (stop3 T w, shift3 T w) ∂V3 := lintegral_map mΘ ms
  have h2 : ∫⁻ p, Θ p ∂(V3.map (stop3 T)).prod V3 = ∫⁻ w, ∫⁻ w', Θ (w, w') ∂V3 ∂V3.map (stop3 T) :=
    lintegral_prod _ mΘ.aemeasurable
  have h3 : ∫⁻ w, ∫⁻ w', Θ (w, w') ∂V3 ∂V3.map (stop3 T) = ∫⁻ w, ∫⁻ w', Θ (stop3 T w, w') ∂V3 ∂V3 :=
    lintegral_map mΘ.lintegral_prod_right' (meas_stop3 T)
  rw [← h1, hl, h2, h3]

theorem measurable_fullPath_comp {α : Type*} [MeasurableSpace α] {f : α → Fin 3 → ℝ} {g : α → Fin 3 → HalfPath}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => fullPath (f a) (g a) := by
  have h := measurable_fullPath2.comp (hf.prodMk hg)
  exact h

theorem measurable_endFrom (T : ℝ≥0) : Measurable fun p : HalfPath × (Fin 3 → HalfPath) => fullPath (axis (p.1 T)) p.2 := by
  have h0 : Measurable fun p : HalfPath × (Fin 3 → HalfPath) => p.1 T := (measurable_eval T).comp measurable_fst
  have h1 := axis_measurable.comp h0
  exact measurable_fullPath_comp h1 measurable_snd

/-- The path after the time `T`, given the path before. -/
def after (Ψ : HalfPath × HalfPath → ℝ≥0∞) (T : ℝ≥0) (x : HalfPath) : ℝ≥0∞ :=
  ∫⁻ w, Ψ (x, fullPath (axis (x T)) w) ∂V3

theorem measurable_after {Ψ : HalfPath × HalfPath → ℝ≥0∞} (hΨ : Measurable Ψ) (T : ℝ≥0) : Measurable (after Ψ T) := by
  have h2 := measurable_endFrom T
  have f1 : Measurable fun p : HalfPath × (Fin 3 → HalfPath) => p.1 := measurable_fst
  have h3 := hΨ.comp (f1.prodMk h2)
  have h4 := h3.lintegral_prod_right' (ν := V3)
  exact h4

/-- The end point. -/
def endPt (v : Fin 3 → ℝ) (T : ℝ≥0) (w : Fin 3 → HalfPath) : Fin 3 → ℝ := fun i => v i + w i T

theorem measurable_endPt (v : Fin 3 → ℝ) (T : ℝ≥0) : Measurable (endPt v T) :=
  measurable_pi_iff.2 fun i => ((measurable_eval T).comp (measurable_pi_apply i)).const_add _

theorem endPt_stop (v : Fin 3 → ℝ) (T : ℝ≥0) (w : Fin 3 → HalfPath) : endPt v T (stop3 T w) = endPt v T w := by
  funext i; change v i + w i (min T T) = v i + w i T; rw [min_self]

theorem shift_fullPath (v : Fin 3 → ℝ) (T : ℝ≥0) (w : Fin 3 → HalfPath) :
    S04L1.shiftPath T (fullPath v w) = fullPath (endPt v T (stop3 T w)) (shift3 T w) := by
  rw [endPt_stop]
  ext t
  change nrm (fun i => v i + w i (T + t)) = nrm fun i => v i + w i T + (w i (T + t) - w i T)
  congr 1; funext i; ring

theorem after_eq {v : Fin 3 → ℝ} {Ψ : HalfPath × HalfPath → ℝ≥0∞} (hΨ : Measurable Ψ) (T : ℝ≥0) {w : Fin 3 → HalfPath}
    (hw : endPt v T w ≠ 0) :
    ∫⁻ w', Ψ (fullPath v (stop3 T w), fullPath (endPt v T (stop3 T w)) w') ∂V3 = after Ψ T (stopPath T (fullPath v w)) := by
  have e3 : fullPath v (stop3 T w) = stopPath T (fullPath v w) := rfl
  have e4 : stopPath T (fullPath v w) T = nrm (endPt v T w) := by
    change nrm (fun i => v i + w i (min T T)) = nrm fun i => v i + w i T
    rw [min_self]
  unfold after
  rw [e3, e4, endPt_stop]
  exact lintegral_fullPath_congr hw (nrm_axis (nrm_nonneg' _)).symm
    (F := fun x => Ψ (stopPath T (fullPath v w), x)) (hΨ.comp measurable_prodMk_left)

theorem measurable_joint (v : Fin 3 → ℝ) (T : ℝ≥0) {Ψ : HalfPath × HalfPath → ℝ≥0∞} (hΨ : Measurable Ψ) :
    Measurable fun p : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) => Ψ (fullPath v p.1, fullPath (endPt v T p.1) p.2) := by
  have f1 : Measurable fun p : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) => p.1 := measurable_fst
  have f2 : Measurable fun p : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) => p.2 := measurable_snd
  have h1 := (measurable_endPt v T).comp f1
  have h2 := measurable_fullPath_comp h1 f2
  have h3 := (measurable_fullPath v).comp f1
  have h4 := hΨ.comp (h3.prodMk h2)
  exact h4

theorem fullPath_markov {v : Fin 3 → ℝ} (hv : v ≠ 0) (T : ℝ≥0) {Ψ : HalfPath × HalfPath → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ w, Ψ (stopPath T (fullPath v w), S04L1.shiftPath T (fullPath v w)) ∂V3 =
      ∫⁻ b, dens (nrm v) T b * ∫⁻ w, Ψ (stopPath T (lin 1 0 (nrm v) b), fullPath (axis (nrm v + b T)) w) ∂V3 ∂MoT.wiener := by
  have mΘ := measurable_joint v T hΨ
  have s0 : ∫⁻ w, Ψ (stopPath T (fullPath v w), S04L1.shiftPath T (fullPath v w)) ∂V3 =
      ∫⁻ w, Ψ (fullPath v (stop3 T w), fullPath (endPt v T (stop3 T w)) (shift3 T w)) ∂V3 :=
    lintegral_congr fun w => by rw [shift_fullPath]; rfl
  have s1 : ∫⁻ w, ∫⁻ w', Ψ (fullPath v (stop3 T w), fullPath (endPt v T (stop3 T w)) w') ∂V3 ∂V3 =
      ∫⁻ w, after Ψ T (stopPath T (fullPath v w)) ∂V3 := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_end_ne hv T] with w hw using after_eq hΨ T hw
  have s2 := lintegral_stop_shift T mΘ
  rw [s0, s2, s1, lintegral_stop_fullPath hv T (measurable_after hΨ T)]
  refine lintegral_congr fun b => ?_
  have e5 : stopPath T (lin 1 0 (nrm v) b) T = nrm v + b T := by
    change nrm v + √1 * b (min T T) + 0 * _ = _
    rw [min_self, Real.sqrt_one]; ring
  unfold after
  rw [e5]

end CriticalFK.P35
