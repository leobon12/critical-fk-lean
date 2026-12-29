import CriticalFK.P11CircleProbe

noncomputable section
open Set MeasureTheory Filter Topology Metric QuantumZipper IGBlueprint
open scoped Classical
namespace CriticalFK.P11
open IGBlueprint.Lib IGBlueprint.Lib.N76_1Fin
open N76_1CircleIndex N76_1ZeroWidth N76_1ChartIndex

/-- Joint measurability of the extended angular evaluation. -/
theorem measurable_circle_eval {A : Type*} [MetricSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] {c : A → CurveIndex} (hc : Continuous c) :
    Measurable (fun p : A × ℂ => circleEval (c p.1, 0) p.2) := by
  apply measurable_uncurry_of_continuous_of_measurable (u := fun a v => circleEval (c a, 0) v)
  · intro v
    by_cases hv : v ∈ sphere (0 : ℂ) 1
    · have he : (fun a => circleEval (c a, 0) v) = fun a => c a ⟨v, hv⟩ := by
        funext a
        exact circleEval_coe _ ⟨v, hv⟩
      rw [he]
      exact (BoundedContinuousFunction.lipschitz_eval_const ⟨v, hv⟩).continuous.comp hc
    · have he : (fun a => circleEval (c a, 0) v) = fun _ => (0 : ℂ) := by
        funext a
        exact Function.extend_apply' _ _ _ (by
          rintro ⟨u, hu⟩
          exact hv (hu ▸ u.property))
      rw [he]
      exact continuous_const
  · intro a
    exact measurable_circleEval _

/-- One common image-circle class for centers in a small closed disk. -/
theorem circle_family_room {U V : Window} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U)) {z : ℂ} {r ρ δ : ℝ}
    (hr : 0 < r) (_hδ : 0 ≤ δ) (hδr : δ + r < ρ)
    (hρ : closedBall z ρ ⊆ points V) :
    ∃ i B k l : ℕ,
      Continuous (fun a : closedBall (0 : ℂ) δ => curve F (z + a.val) r) ∧
      (∀ a : closedBall (0 : ℂ) δ, ∀ s, 0 < s → s ≤ aa k →
        (curve F (z + a.val) r, s) ∈ good U (rr i) ((B : ℝ) + 1) (aa k) (mm l) 0) ∧
      (∀ w ∈ closedBall z ρ, F w ∈ buffer U ((B : ℝ) + 1) (aa k)) := by
  obtain ⟨B, k, m, hR⟩ := exists_room hF hi hm hρ
  obtain ⟨i, hi'⟩ := (((rr_tendsto.const_mul r).const_add δ).eventually
    (Iio_mem_nhds (show δ + r * 1 < ρ by simpa using hδr))).exists
  obtain ⟨l, hl⟩ := (mm_tendsto.eventually (Iio_mem_nhds (mul_pos hR.pos hr))).exists
  have hB (a : closedBall (0 : ℂ) δ) : closedBall (z + a.val) (r * rr i) ⊆ closedBall z ρ := by
    apply ball_in
    rw [add_sub_cancel_left]
    have ha := mem_closedBall_zero_iff.1 a.property
    linarith
  have hB' (a : closedBall (0 : ℂ) δ) : closedBall (z + a.val) r ⊆ closedBall z ρ :=
    (closedBall_subset_closedBall (le_mul_of_one_le_right hr.le (one_lt_rr i).le)).trans (hB a)
  refine ⟨i, B, k, l, ?_, ?_, hR.buf⟩
  · refine Metric.continuous_iff.2 fun a ε hε => ?_
    obtain ⟨η, hη, he⟩ := chartCurve_modulus hF (isCompact_closedBall z ρ) hρ ε hε
    refine ⟨η, hη, fun a' ha' => ?_⟩
    rw [curve_eq hF hr.le ((hB' a').trans hρ), curve_eq hF hr.le ((hB' a).trans hρ)]
    apply he _ _ _ _ _ _ (hB' a') (hB' a)
    simpa only [sub_self, abs_zero, add_zero, add_sub_add_left_eq_sub,
      ← dist_eq_norm, Subtype.dist_eq] using ha'
  · intro a s hs hsa
    exact curve_good hF hρ hR hr (one_lt_rr i).le (hB a)
      (by simpa only [pow_zero, mul_one] using hl.le) hs hsa

/-- Read the angular extension as the physical image on its full-measure circle. -/
theorem circle_eval_image {V : Window} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (points V)) {z : ℂ} {r δ : ℝ} (hr : 0 ≤ r)
    (hB : closedBall z (δ + r) ⊆ points V) (a : closedBall (0 : ℂ) δ)
    {v : ℂ} (hv : ‖v‖ = 1) :
    circleEval (curve F (z + a.val) r, 0) v = F (z + a.val + r • v) := by
  let u : UnitCircle := ⟨v, by simpa [mem_sphere, dist_zero_right] using hv⟩
  change circleEval (curve F (z + a.val) r, 0) u.val = _
  rw [circleEval_coe]
  apply curve_apply hF hr
  apply Subset.trans (ball_in ?_) hB
  rw [add_sub_cancel_left]
  linarith [mem_closedBall_zero_iff.1 a.property]

end CriticalFK.P11
