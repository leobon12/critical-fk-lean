import MoT.S03TWN

/-! P105: the two shift invariant radial measures. `radW a`: Lebesgue height, two-sided
Brownian motion of variance rate two with drift `a`. `radD a`: height `e^{-ax} dx`, drift `-a`
away from zero. Shift invariance, and the likelihood `e^{-a X(v)}` on paths stopped at `v`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT MoT.Anc MoT.Pf.S24_N7
open scoped NNReal ENNReal Real

namespace CriticalFK.P105

def lin (a : ℝ) : C(ℝ, ℝ) := ⟨fun t => a * t, by fun_prop⟩

def radW (a : ℝ) : Measure C(ℝ, ℝ) := (volume.prod muW).map (chi (lin a))

def expHeight (a : ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (Real.exp (-a * x))

def radD (a : ℝ) : Measure C(ℝ, ℝ) := ((expHeight a).prod muW).map (chi (tri a))

instance (a : ℝ) : SFinite (expHeight a) := by unfold expHeight; infer_instance
instance (a : ℝ) : SFinite (radW a) := by unfold radW; infer_instance
instance (a : ℝ) : SFinite (radD a) := by unfold radD; infer_instance

theorem meas_ev (t : ℝ) : Measurable fun X : C(ℝ, ℝ) => X t := (continuous_eval_const t).measurable

theorem expHeight_eq {a : ℝ} (ha : 0 < a) : expHeight a = ENNReal.ofReal a • expLift a := by
  unfold expHeight expLift
  rw [← withDensity_smul _ (by fun_prop)]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul ha.le, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, neg_mul]

theorem radD_eq {a : ℝ} (ha : 0 < a) : radD a = ENNReal.ofReal a • liftLaw a := by
  rw [radD, expHeight_eq ha, Measure.prod_smul_left, Measure.map_smul _ (meas_chi _).aemeasurable, liftLaw_eq]

theorem shiftC_apply (s : ℝ) (X : C(ℝ, ℝ)) (t : ℝ) : shiftC s X t = X (t + s) := rfl

theorem shiftC_zero (X : C(ℝ, ℝ)) : shiftC 0 X = X := by ext t; simp [shiftC_apply]

/-! ## Shift invariance -/

theorem radD_shift {a : ℝ} (ha : 0 < a) (s : ℝ) : (radD a).map (shiftC s) = radD a := by
  have e : (fun X : C(ℝ, ℝ) => toR fun t => X (t + s)) = shiftC s := funext fun X => toR_coe (shiftC s X)
  have h := n7_shift a ha s
  rw [e] at h
  rw [radD_eq ha, Measure.map_smul _ (meas_shiftC s).aemeasurable, h]

/-- Skew translation of the first coordinate. -/
theorem mp_shear {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν] {f : Z → Z} (hf : MeasurePreserving f ν ν)
    {h : Z → ℝ} (hh : Measurable h) :
    MeasurePreserving (fun p : ℝ × Z => (p.1 + h p.2, f p.2)) (volume.prod ν) (volume.prod ν) := by
  have h1 : MeasurePreserving (fun p : Z × ℝ => (f p.1, p.2 + h p.1)) (ν.prod volume) (ν.prod volume) :=
    hf.skew_product (g := fun z x => x + h z) (measurable_snd.add (hh.comp measurable_fst))
      (ae_of_all _ fun z => (measurePreserving_add_right volume (h z)).map_eq)
  exact (Measure.measurePreserving_swap.comp h1).comp Measure.measurePreserving_swap

theorem radW_shift (a s : ℝ) : (radW a).map (shiftC s) = radW a := by
  have h := mp_shear (ν := muW) (f := incr s) ⟨meas_incr s, muW_incr s⟩ (h := fun w => √2 * w s + a * s)
    (((meas_ev s).const_mul _).add_const _)
  unfold radW
  rw [Measure.map_map (meas_shiftC s) (meas_chi _)]
  conv_rhs => rw [← h.map_eq, Measure.map_map (meas_chi _) h.measurable]
  congr 1
  funext p
  ext t
  show p.1 + √2 * p.2 (t + s) + a * (t + s) = p.1 + (√2 * p.2 s + a * s) + √2 * (p.2 (t + s) - p.2 s) + a * t
  ring

/-! ## Stopped paths -/

def stop (v : ℝ) (X : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun t => X (min t v), by fun_prop⟩

theorem stop_apply (v : ℝ) (X : C(ℝ, ℝ)) (t : ℝ) : stop v X t = X (min t v) := rfl

theorem meas_stop (v : ℝ) : Measurable (stop v) := by
  rw [ContinuousMap.measurable_iff_eval]
  exact fun t => meas_ev (min t v)

theorem stop_stop {v u : ℝ} (h : v ≤ u) (X : C(ℝ, ℝ)) : stop v (stop u X) = stop v X := by
  ext t
  rw [stop_apply, stop_apply, stop_apply, min_eq_left ((min_le_right t v).trans h)]

theorem stop_stop' {v u : ℝ} (h : v ≤ u) (X : C(ℝ, ℝ)) : stop u (stop v X) = stop v X := by
  ext t
  rw [stop_apply, stop_apply, stop_apply, min_assoc, min_eq_right h]

theorem stop_eq (v : ℝ) (X : C(ℝ, ℝ)) : stop v X = shiftC (-v) (stop 0 (shiftC v X)) := by
  ext t
  show X (min t v) = X (min (t + -v) 0 + v)
  congr 1
  rcases le_total t v with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]; ring
  · rw [min_eq_right h, min_eq_right (by linarith)]; ring

theorem ae_chi_zero (m : Measure ℝ) [SFinite m] (g : C(ℝ, ℝ)) (hg : g 0 = 0) : ∀ᵐ p ∂m.prod muW, chi g p 0 = p.1 := by
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := m) (ν := muW)).ae muW_zero] with p hp
  show p.1 + √2 * p.2 0 + g 0 = p.1
  rw [hp, hg]; ring

def pastWt (a v : ℝ) (X : C(ℝ, ℝ)) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-a * X v))

theorem meas_wt (a v : ℝ) : Measurable (pastWt a v) := ((meas_ev v).const_mul _).exp.ennreal_ofReal

theorem stop_zero_law (a : ℝ) : (radD a).map (stop 0) = ((radW a).withDensity (pastWt a 0)).map (stop 0) := by
  have e1 : (radW a).withDensity (pastWt a 0) = ((expHeight a).prod muW).map (chi (lin a)) := by
    unfold radW expHeight
    rw [withDensity_map' _ (meas_chi _) (meas_wt a 0), prod_withDensity_left (by fun_prop)]
    congr 1
    refine withDensity_congr_ae ?_
    filter_upwards [ae_chi_zero volume (lin a) (by simp [lin])] with p hp
    show ENNReal.ofReal (Real.exp (-a * chi (lin a) p 0)) = _
    rw [hp]
  rw [e1, radD, Measure.map_map (meas_stop 0) (meas_chi _), Measure.map_map (meas_stop 0) (meas_chi _)]
  congr 1
  funext p
  ext t
  show p.1 + √2 * p.2 (min t 0) + -(a * |min t 0|) = p.1 + √2 * p.2 (min t 0) + a * min t 0
  rw [abs_of_nonpos (min_le_right t 0)]; ring

/-- **The past likelihood** of the radial paths. -/
theorem stop_law {a : ℝ} (ha : 0 < a) (v : ℝ) :
    (radD a).map (stop v) = ((radW a).withDensity (pastWt a v)).map (stop v) := by
  have e : stop v = shiftC (-v) ∘ stop 0 ∘ shiftC v := funext (stop_eq v)
  have e2 : (radW a).withDensity (pastWt a 0) = ((radW a).withDensity (pastWt a v)).map (shiftC v) := by
    conv_lhs => rw [← radW_shift a v]
    rw [withDensity_map' _ (meas_shiftC v) (meas_wt a 0)]
    congr 2
    funext X
    show ENNReal.ofReal (Real.exp (-a * X (0 + v))) = _
    rw [zero_add]; rfl
  have m1 := meas_shiftC v
  have m2 := meas_stop 0
  have m3 := meas_shiftC (-v)
  rw [e, ← Measure.map_map m3 (m2.comp m1), ← Measure.map_map m2 m1, ← Measure.map_map m3 (m2.comp m1),
    ← Measure.map_map m2 m1, radD_shift ha, ← e2, stop_zero_law]

/-- For functionals of the path stopped at `v`. -/
theorem lintegral_past {a : ℝ} (ha : 0 < a) (v : ℝ) {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G)
    (hs : ∀ X, G (stop v X) = G X) : ∫⁻ X, G X ∂radD a = ∫⁻ X, pastWt a v X * G X ∂radW a := by
  have h := congrArg (fun μ => ∫⁻ X, G X ∂μ) (stop_law ha v)
  simp only [lintegral_map hG (meas_stop v), hs] at h
  rw [h, lintegral_withDensity_eq_lintegral_mul _ (meas_wt a v) hG]; rfl

theorem lintegral_past' {a : ℝ} (ha : 0 < a) (v : ℝ) {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G)
    (hs : ∀ X, G (stop v X) = G X) :
    ∫⁻ X, G X ∂radW a = ∫⁻ X, ENNReal.ofReal (Real.exp (a * X v)) * G X ∂radD a := by
  have hm : Measurable fun X : C(ℝ, ℝ) => ENNReal.ofReal (Real.exp (a * X v)) := ((meas_ev v).const_mul _).exp.ennreal_ofReal
  have h := lintegral_past ha v (hm.mul hG) fun X => by rw [Pi.mul_apply, Pi.mul_apply, hs]; simp [stop_apply]
  refine Eq.trans ?_ h.symm
  refine lintegral_congr fun X => ?_
  rw [Pi.mul_apply, ← mul_assoc]
  have : pastWt a v X * ENNReal.ofReal (Real.exp (a * X v)) = 1 := by
    unfold pastWt
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
  rw [this, one_mul]

end CriticalFK.P105
