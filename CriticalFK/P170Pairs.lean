import CriticalFK.P170Chain

/-! P170: the two bounds for the number of loops separating two points. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P170
open S08 ST3
open ST2 (SphereProbability reembeddedArea normalizingMap DistinctMarks)
open IGBlueprint (pt pole)

variable {ν : Measure LoopCollection} {I : ℝ} {Q : Measure ChainShape} [IsProbabilityMeasure Q]

/-- Mean value of an observable of logarithmic radius and span. -/
def chainMean (I : ℝ) (Q : Measure ChainShape) (f : ℝ × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal I * ∫⁻ t, ∫⁻ a, f (t, a.2.1) ∂Q

theorem chainMean_shift (f : ℝ × ℝ → ℝ≥0∞) (c : ℝ) :
    chainMean I Q (fun x => f (x.1 - c, x.2)) = chainMean I Q f := by
  unfold chainMean
  rw [lintegral_sub_right_eq_self (fun t => ∫⁻ a, f (t, a.2.1) ∂Q) c]

/-- A crossing of `0` and `z` in terms of radius and span. -/
theorem crossing_le (lo hi : ℝ≥0∞) (μ : SphereProbability) {z : ℂ} (hz : z ≠ 0) (η : Loop) :
    crossing lo hi μ (pt 0) (pt z) η ≤ if surroundsZero η then
      upObs lo (reembeddedArea (P65.affineMap z 0 hz) μ)
        (logRadius η - Real.log ‖z‖, loopSpan η) else 0 := by
  unfold crossing
  split_ifs with h h0
  · obtain ⟨-, h1, h2⟩ := h
    have hi := (infty_mem_of_outer h1).2
    have hcond : logRadius η - Real.log ‖z‖ ≤ loopSpan η ∧
        lo ≤ (reembeddedArea (P65.affineMap z 0 hz) μ : Measure Sph)
          (disc (logRadius η - Real.log ‖z‖ + loopSpan η + 1)) := by
      constructor
      · have h3 : (OnePoint.some z : Sph) ∉ disc (logRadius η - loopSpan η) := fun h4 =>
          disjoint_left.1 (disjoint_inner_outer η) (disc_subset_inner h0 hi h4) h1
        rw [mem_disc, not_lt, ← Real.le_log_iff_exp_le (norm_pos_iff.2 hz)] at h3
        linarith
      · rw [area_scale, show logRadius η - Real.log ‖z‖ + loopSpan η + 1 + Real.log ‖z‖ =
          logRadius η + loopSpan η + 1 by ring]
        exact h2.1.trans (measure_mono (inner_subset_disc h0 hi (by linarith)))
    unfold upObs
    exact (ite_eq_left hcond).ge
  · exact absurd h.1 h0
  · exact zero_le
  · exact le_rfl

theorem le_crossing (lo hi : ℝ≥0∞) (μ : SphereProbability) {z : ℂ} (hz : z ≠ 0) (η : Loop)
    (hη : (OnePoint.infty : Sph) ∉ η.trace) :
    (if surroundsZero η then
      loObs lo hi (reembeddedArea (P65.affineMap z 0 hz) μ)
        (logRadius η - Real.log ‖z‖, loopSpan η) else 0) ≤ crossing lo hi μ (pt 0) (pt z) η := by
  split_ifs with h0
  · unfold loObs
    split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := h
      simp only at h1 h2 h3
      rw [area_scale, show logRadius η - Real.log ‖z‖ - loopSpan η + Real.log ‖z‖ =
        logRadius η - loopSpan η by ring] at h2
      rw [area_scale, show logRadius η - Real.log ‖z‖ + loopSpan η + 1 + Real.log ‖z‖ =
        logRadius η + loopSpan η + 1 by ring] at h3
      have hcond : pt 0 ∈ loopInterior η ∧ pt z ∈ outer η ∧
          (μ : Measure Sph) (loopInterior η) ∈ Icc lo hi := by
        refine ⟨h0, compl_outer_subset h0 hη ?_, h2.trans (measure_mono (disc_subset_inner h0 hη)),
          (measure_mono (inner_subset_disc h0 hη (by linarith))).trans h3⟩
        rw [← Real.lt_log_iff_exp_lt (norm_pos_iff.2 hz)]
        linarith
      exact (ite_eq_left hcond).ge
    · exact zero_le
  · exact zero_le

theorem inf_fixed (a b : ℂ) (ha : a ≠ 0) :
    P65.affineMap a b ha OnePoint.infty = OnePoint.infty := P65.affineMap_pole a b ha

/-- Moving the first point to the origin. -/
theorem pair_translate (hT : TranslationInvariant ν) (lo hi : ℝ≥0∞) (μ : SphereProbability) (x y : ℂ) :
    meanSum ν (crossing lo hi μ (pt x) (pt y)) =
      meanSum ν (crossing lo hi (reembeddedArea (P65.affineMap 1 x one_ne_zero) μ) (pt 0) (pt (y - x))) := by
  rw [meanSum_map (hT x) (measurable_crossing lo hi μ (pt x) (pt y))]
  have e1 : pt x = P65.affineMap 1 x one_ne_zero (pt 0) := by
    rw [P65.affineMap_pt]; congr 1; ring
  have e2 : pt y = P65.affineMap 1 x one_ne_zero (pt (y - x)) := by
    rw [P65.affineMap_pt]; congr 1; ring
  have e : (fun η : Loop => crossing lo hi μ (pt x) (pt y) (η.map (P65.affineMap 1 x one_ne_zero))) =
      crossing lo hi (reembeddedArea (P65.affineMap 1 x one_ne_zero) μ) (pt 0) (pt (y - x)) := by
    funext η
    conv_lhs => rw [e1, e2]
    exact crossing_map (inf_fixed _ _ _) _ _ _
  rw [e]

theorem distinct_sub {x y : ℂ} (h : DistinctMarks ![pt x, pt y, pole]) : y - x ≠ 0 := by
  intro e
  have : (0 : Fin 3) = 1 := h (by simp [(sub_eq_zero.1 e).symm])
  exact absurd this (by decide)

/-- **Upper bound for the loops separating `x` and `y`.** -/
theorem pair_upper (hC : chainCampbell ν = ENNReal.ofReal I • (volume : Measure ℝ).prod Q)
    (hT : TranslationInvariant ν) (lo hi : ℝ≥0∞) (μ : SphereProbability) {x y : ℂ}
    (h : DistinctMarks ![pt x, pt y, pole]) :
    meanSum ν (crossing lo hi μ (pt x) (pt y)) ≤
      marked (fun m => chainMean I Q (upObs lo m)) μ ![pt x, pt y, pole] := by
  have hz := distinct_sub h
  rw [marked, ite_eq_left h, ← normalizing_affine hz, ← P49.reembeddedArea_comp, pair_translate hT]
  set m := reembeddedArea (P65.affineMap 1 x one_ne_zero) μ
  set m' := reembeddedArea (P65.affineMap (y - x) 0 hz) m
  rw [← chainMean_shift (upObs lo m') (Real.log ‖y - x‖), chainMean,
    ← campbell_iter hC (f := fun x' : ℝ × ℝ => upObs lo m' (x'.1 - Real.log ‖y - x‖, x'.2))
      ((measurable_upObs lo m').comp ((measurable_fst.sub_const _).prodMk measurable_snd))]
  exact lintegral_mono fun Γ => ENNReal.tsum_le_tsum fun i => crossing_le lo hi m hz _

/-- **Lower bound for the loops separating `x` and `y`.** -/
theorem pair_lower (hC : chainCampbell ν = ENNReal.ofReal I • (volume : Measure ℝ).prod Q)
    (hT : TranslationInvariant ν)
    (hinf : ∀ᵐ Γ ∂ν, ∀ i : Occurrence Γ, (OnePoint.infty : Sph) ∉ (occurrenceLoop i).trace)
    (lo hi : ℝ≥0∞) (μ : SphereProbability) {x y : ℂ} (h : DistinctMarks ![pt x, pt y, pole]) :
    marked (fun m => chainMean I Q (loObs lo hi m)) μ ![pt x, pt y, pole] ≤
      meanSum ν (crossing lo hi μ (pt x) (pt y)) := by
  have hz := distinct_sub h
  rw [marked, ite_eq_left h, ← normalizing_affine hz, ← P49.reembeddedArea_comp, pair_translate hT]
  set m := reembeddedArea (P65.affineMap 1 x one_ne_zero) μ
  set m' := reembeddedArea (P65.affineMap (y - x) 0 hz) m
  rw [← chainMean_shift (loObs lo hi m') (Real.log ‖y - x‖), chainMean,
    ← campbell_iter hC (f := fun x' : ℝ × ℝ => loObs lo hi m' (x'.1 - Real.log ‖y - x‖, x'.2))
      ((measurable_loObs lo hi m').comp ((measurable_fst.sub_const _).prodMk measurable_snd))]
  refine lintegral_mono_ae ?_
  filter_upwards [hinf] with Γ hΓ
  exact ENNReal.tsum_le_tsum fun i => le_crossing lo hi m hz _ (hΓ i)

end CriticalFK.P170
