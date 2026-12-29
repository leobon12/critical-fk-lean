import CriticalFK.P170LoopFormula

/-! P170: the Brownian loop integral through pairs of points with a continuous weight. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology MoT.Lev MoT.S24N5A
open scoped ENNReal NNReal Classical
namespace CriticalFK.P170
open CriticalFK.ST3

/-- The bridges of the definition of the loop measure are the bridges of this file. -/
theorem bridgeLoop_eq (z : ℂ) {t : ℝ} (ht : 0 < t) (W : WienerPath) :
    bridgeLoop z t W = lp (t.toNNReal, br z z t.toNNReal (scl (NNReal.sqrt t.toNNReal) (P13.complexPath W))) := by
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.2 ht
  refine congrArg loopOf (ContinuousMap.ext fun x => ?_)
  obtain ⟨r, hr, rfl⟩ := circle_rep x
  have hcl : br z z t.toNNReal (scl (NNReal.sqrt t.toNNReal) (P13.complexPath W)) t.toNNReal =
      br z z t.toNNReal (scl (NNReal.sqrt t.toNNReal) (P13.complexPath W)) 0 := by
    rw [br_zero, br_end _ _ ht' le_rfl]
  rw [cyc_eval hcl ⟨hr.1, hr.2.le⟩]
  change AddCircle.liftIco (1 : ℝ) 0 (bridgeValue z t W) _ = _
  rw [AddCircle.liftIco_zero_coe_apply hr, bridgeValue]
  congr 1
  have hr1 : r.toNNReal ≤ 1 := Real.toNNReal_le_one.2 hr.2.le
  have e1 : min (r.toNNReal * t.toNNReal) t.toNNReal = r.toNNReal * t.toNNReal :=
    min_eq_left (mul_le_of_le_one_left zero_le hr1)
  have e2 : frac (r.toNNReal * t.toNNReal) t.toNNReal = r := by
    rw [frac, e1, NNReal.coe_mul, mul_div_assoc, div_self (NNReal.coe_ne_zero.2 ht'.ne'), mul_one,
      Real.coe_toNNReal _ hr.1]
  have e3 (s : ℝ≥0) : scl (NNReal.sqrt t.toNNReal) (P13.complexPath W) (s * t.toNNReal) =
      ((Real.sqrt t : ℝ) : ℂ) * complexCoordinate (W s) := by
    change (((NNReal.sqrt t.toNNReal : ℝ≥0) : ℝ) : ℂ) * P13.complexPath W (s * t.toNNReal / NNReal.sqrt t.toNNReal ^ 2) = _
    rw [NNReal.sq_sqrt, mul_div_assoc, div_self ht'.ne', mul_one, Real.coe_sqrt, Real.coe_toNNReal t ht.le]
    rfl
  have e4 := e3 0
  have e5 := e3 1
  rw [zero_mul] at e4; rw [one_mul] at e5
  rw [br_apply, e1, e2, e3, e4, e5]
  ring

/-- **The loop integral through pairs of points.** -/
theorem loopIntegral_pairs (U : Set Sphere) {f : Loop → ℝ≥0∞} {F : Loop → ℝ≥0∞} (hF : Measurable F)
    (hFf : ∀ a, (a.trace ⊆ U → F a = f a) ∧ (¬ a.trace ⊆ U → F a = 0)) {ρ : ℂ → ℝ} (hρ : Continuous ρ) {c C : ℝ} (hc : 0 < c)
    (hρc : ∀ z, c ≤ ρ z ∧ ρ z ≤ C) :
    brownianLoopIntegral U f = 2⁻¹ * pairSum (fun z => ENNReal.ofReal (ρ z))
      (fun p => F (lp p) / ar (fun z => ENNReal.ofReal (ρ z)) p ^ 2) := by
  set Λ : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (ρ z) with hΛd
  have hΛ : Measurable Λ := ENNReal.measurable_ofReal.comp hρ.measurable
  have mΘ : Measurable fun p => F (lp p) / ar Λ p ^ 2 :=
    (hF.comp measurable_lp).div ((measurable_ar hΛ).pow_const 2)
  have hr : Rootless fun p => F (lp p) / ar Λ p ^ 2 := fun b c hb hc ω₁ ω₂ h1 h2 h3 h4 => by
    have h5 : F (lp (b + c, ps b ω₁ ω₂)) = F (lp (c + b, ps c ω₂ ω₁)) := rootless_lp F b c hb hc ω₁ ω₂ h1 h2 h3 h4
    beta_reduce
    rw [h5, rootless_ar Λ b c hb hc ω₁ ω₂ h1 h2 h3 h4]
  have har (t : ℝ≥0) (ht : 0 < t) (ω : PathC) : ar Λ (t, ω) ≠ 0 ∧ ar Λ (t, ω) ≠ ⊤ := by
    have hv : (volume (Ioo (0 : ℝ) t)) = ENNReal.ofReal t := by rw [Real.volume_Ioo, sub_zero]
    constructor
    · have h1 : ENNReal.ofReal c * ENNReal.ofReal t ≤ ar Λ (t, ω) := by
        rw [← hv, ← setLIntegral_const]
        exact lintegral_mono fun s => ENNReal.ofReal_le_ofReal (hρc _).1
      refine (lt_of_lt_of_le ?_ h1).ne'
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc).ne' (ENNReal.ofReal_pos.2 (NNReal.coe_pos.2 ht)).ne'
    · have h1 : ar Λ (t, ω) ≤ ENNReal.ofReal C * ENNReal.ofReal t := by
        rw [← hv, ← setLIntegral_const]
        exact lintegral_mono fun s => ENNReal.ofReal_le_ofReal (hρc _).2
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h1
  have hcancel (t : ℝ≥0) (ht : 0 < t) (ω : PathC) :
      ar Λ (t, ω) * (ar Λ (t, ω) * (F (lp (t, ω)) / ar Λ (t, ω) ^ 2)) = F (lp (t, ω)) := by
    obtain ⟨h0, h1⟩ := har t ht ω
    rw [← mul_assoc, ← sq, ENNReal.mul_div_cancel (pow_ne_zero 2 h0) (ENNReal.pow_ne_top h1)]
  rw [← two_point mΘ hr hΛ, ← lintegral_const_mul' _ _ (by simp), brownianLoopIntegral]
  have hmain (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) (z : ℂ) : ENNReal.ofReal (1 / (4 * Real.pi * t ^ 2)) *
      ∫⁻ W : WienerPath, (if (bridgeLoop z t W).trace ⊆ U then f (bridgeLoop z t W) else 0)
        ∂BouRabeeGwynne.euclideanWienerLaw 2 =
      2⁻¹ * (ENNReal.ofReal (1 / t) * rooted (fun p => F (lp p)) t.toNNReal z) := by
    have ht' : 0 < t.toNNReal := Real.toNNReal_pos.2 ht
    have ht0 : 0 < t := ht
    have m1 : Measurable fun w : PathC => F (lp (t.toNNReal, br z z t.toNNReal w)) :=
      hF.comp (measurable_lp.comp (measurable_const.prodMk
        (measurable_br measurable_const measurable_const measurable_const measurable_id)))
    have ms : Measurable (scl (NNReal.sqrt t.toNNReal)) := measurable_path fun s => (measurable_evalC _).const_mul _
    have e1 : ∫⁻ W : WienerPath, (if (bridgeLoop z t W).trace ⊆ U then f (bridgeLoop z t W) else 0)
        ∂BouRabeeGwynne.euclideanWienerLaw 2 = ∫⁻ w, F (lp (t.toNNReal, br z z t.toNNReal w)) ∂wienerC := by
      rw [← lint_scl (NNReal.sqrt_pos.2 ht') m1, ← P13.complexPath_law,
        lintegral_map (f := fun w => F (lp (t.toNNReal, br z z t.toNNReal (scl (NNReal.sqrt t.toNNReal) w))))
          (m1.comp ms) P13.complexPath_measurable]
      refine lintegral_congr fun W => ?_
      rw [← bridgeLoop_eq z ht]
      split_ifs with h
      · exact ((hFf _).1 h).symm
      · exact ((hFf _).2 h).symm
    rw [e1, rooted, Real.coe_toNNReal t ht0.le, gd_zero, ← mul_assoc, ← mul_assoc]
    congr 1
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
    have hp := Real.pi_pos
    rw [h2, mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp; ring
  have m3 : Measurable fun q : ℂ × ℝ => 2⁻¹ * (ENNReal.ofReal (1 / q.2) * rooted (fun p => F (lp p)) q.2.toNNReal q.1) :=
    ((by fun_prop : Measurable fun q : ℂ × ℝ => ENNReal.ofReal (1 / q.2)).mul
      (measurable_rooted (hF.comp measurable_lp) (measurable_real_toNNReal.comp measurable_snd) measurable_fst)).const_mul _
  rw [lintegral_congr fun z => setLIntegral_congr_fun measurableSet_Ioi fun t ht => hmain t ht z,
    lintegral_lintegral_swap m3.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  beta_reduce
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.2 ht
  have m4 : Measurable fun z => rooted (fun p => F (lp p)) t.toNNReal z :=
    measurable_rooted (hF.comp measurable_lp) measurable_const measurable_id
  rw [lintegral_const_mul _ (m4.const_mul _), lintegral_const_mul _ m4]
  simp only [rooted, hcancel _ ht']

end CriticalFK.P170
