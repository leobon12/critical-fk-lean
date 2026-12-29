import CriticalFK.P112Basic
import IGBlueprint.Lib.N25_6FinHar

/-! A holomorphic function with height in `[0, π]` whose height vanishes at the circle away
from a small arc has a small height at a given point. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace CriticalFK.P100

theorem circle_norm (r θ : ℝ) (hr : 0 ≤ r) : ‖circleMap 0 r θ‖ = r := by
  rw [norm_circleMap_zero, abs_of_nonneg hr]

theorem circle_scale (r θ : ℝ) : circleMap 0 r θ = r * circleMap 0 1 θ := by simp [circleMap]

/-- the angles near `p` -/
def near (p : ℂ) (δ : ℝ) : Set ℝ := Ioc 0 (2 * Real.pi) ∩ {θ | dist (circleMap 0 1 θ) p < δ}

theorem near_meas (p : ℂ) (δ : ℝ) : MeasurableSet (near p δ) :=
  measurableSet_Ioc.inter (isOpen_lt ((continuous_circleMap 0 1).dist continuous_const) continuous_const).measurableSet

theorem near_small (p : ℂ) {η : ℝ} (hη : 0 < η) : ∃ δ > 0, volume.real (near p δ) < η := by
  have h : Tendsto (fun n : ℕ => volume (near p (1 / (n + 1)))) atTop (𝓝 (volume (⋂ n : ℕ, near p (1 / (n + 1))))) := by
    refine tendsto_measure_iInter_atTop (fun n => (near_meas p _).nullMeasurableSet) (fun m n hmn θ hθ => ?_) ⟨0, ?_⟩
    · exact ⟨hθ.1, lt_of_lt_of_le (show dist (circleMap 0 1 θ) p < _ from hθ.2) (Nat.one_div_le_one_div hmn)⟩
    · exact ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)
  have h0 : volume (⋂ n : ℕ, near p (1 / (n + 1))) = 0 := by
    refine Set.Subsingleton.measure_zero (fun x hx y hy => ?_) _
    have e : ∀ x ∈ ⋂ n : ℕ, near p (1 / (n + 1)), x ∈ Ioc 0 (2 * Real.pi) ∧ circleMap 0 1 x = p := by
      intro x hx
      have hx' := mem_iInter.1 hx
      refine ⟨(hx' 0).1, dist_le_zero.1 (le_of_forall_pos_lt_add fun ε hε => ?_)⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      rw [zero_add]; exact lt_trans (hx' n).2 hn
    have hi := injOn_circleMap_of_abs_sub_le (c := 0) (R := 1) one_ne_zero (a := 0) (b := 2 * Real.pi)
      (by rw [zero_sub, abs_neg, abs_of_pos Real.two_pi_pos])
    rw [uIoc_of_le Real.two_pi_pos.le] at hi
    exact hi (e x hx).1 (e y hy).1 ((e x hx).2.trans (e y hy).2.symm)
  rw [h0] at h
  obtain ⟨n, hn⟩ := (h.eventually_lt_const (ENNReal.ofReal_pos.2 hη)).exists
  exact ⟨1 / (n + 1), by positivity, (ENNReal.lt_ofReal_iff_toReal_lt hn.ne_top).1 hn⟩

theorem im_centre {G : ℂ → ℂ} (hd : DifferentiableOn ℂ G (ball 0 1)) {p : ℂ} {δ : ℝ}
    (hb : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (G z).im ∧ (G z).im ≤ Real.pi)
    (hl : ∀ q : ℂ, ‖q‖ = 1 → δ ≤ dist q p → Tendsto (fun z => (G z).im) (𝓝[ball 0 1] q) (𝓝 0)) :
    (G 0).im ≤ volume.real (near p δ) / 2 := by
  set S := Ioc (0 : ℝ) (2 * Real.pi)
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr0 : ∀ n, 0 ≤ r n := fun n => by
    have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp only [r]; linarith
  have hr1 : ∀ n, r n < 1 := fun n => by have : 0 < 1 / ((n : ℝ) + 2) := by positivity
                                         simp only [r]; linarith
  have hrl : Tendsto r atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [r] using tendsto_const_nhds (x := (1 : ℝ)) |>.sub this
  have hmem : ∀ n θ, circleMap 0 (r n) θ ∈ ball (0 : ℂ) 1 := fun n θ => by
    rw [mem_ball_zero_iff, circle_norm _ _ (hr0 n)]; exact hr1 n
  have hcont : ∀ n, Continuous fun θ => (G (circleMap 0 (r n) θ)).im := fun n =>
    Complex.continuous_im.comp (hd.continuousOn.comp_continuous (continuous_circleMap 0 _) (hmem n))
  let f : ℕ → ℝ → ℝ := fun n => (near p δ)ᶜ.indicator fun θ => (G (circleMap 0 (r n) θ)).im
  have hf : Tendsto (fun n => ∫ θ in S, f n θ) atTop (𝓝 (∫ _ in S, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.pi)
      (fun n => ((hcont n).measurable.indicator (near_meas p δ).compl).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun θ => ?_) ?_
    · by_cases h : θ ∈ (near p δ)ᶜ
      · simp only [f, indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (hb _ (hmem n θ)).1]
        exact (hb _ (hmem n θ)).2
      · simp only [f, indicator_of_notMem h, norm_zero]; exact Real.pi_pos.le
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun θ hθ => ?_)
      by_cases h : θ ∈ (near p δ)ᶜ
      · simp only [f, indicator_of_mem h]
        have hq : δ ≤ dist (circleMap 0 1 θ) p := not_lt.1 fun k => h ⟨hθ, k⟩
        refine (hl _ (circle_norm 1 θ zero_le_one) hq).comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hmem n θ⟩)
        have h2 : Tendsto (fun n => ((r n : ℝ) : ℂ) * circleMap 0 1 θ) atTop (𝓝 (((1 : ℝ) : ℂ) * circleMap 0 1 θ)) :=
          ((Complex.continuous_ofReal.tendsto 1).comp hrl).mul_const _
        rw [Complex.ofReal_one, one_mul] at h2
        exact h2.congr fun n => (circle_scale _ _).symm
      · simp only [f, indicator_of_notMem h]; exact tendsto_const_nhds
  rw [integral_zero] at hf
  have hle : ∀ n, 2 * Real.pi * (G 0).im ≤ Real.pi * volume.real (near p δ) + ∫ θ in S, f n θ := by
    intro n
    have hsub : closedBall (0 : ℂ) (r n) ⊆ ball 0 1 := fun z hz => by
      rw [mem_ball_zero_iff]; exact (mem_closedBall_zero_iff.1 hz).trans_lt (hr1 n)
    have h1 : Real.circleAverage G 0 (r n) = G 0 := by
      refine DiffContOnCl.circleAverage ⟨hd.mono (ball_subset_closedBall.trans ?_), hd.continuousOn.mono (closure_ball_subset_closedBall.trans ?_)⟩ <;>
      · rw [abs_of_nonneg (hr0 n)]; exact hsub
    have hci : Continuous fun θ => G (circleMap 0 (r n) θ) :=
      hd.continuousOn.comp_continuous (continuous_circleMap 0 _) (hmem n)
    have h2 : 2 * Real.pi * (G 0).im = ∫ θ in S, (G (circleMap 0 (r n) θ)).im := by
      have e := congrArg Complex.im h1
      rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le, Complex.smul_im] at e
      have e2 : (∫ θ in S, G (circleMap 0 (r n) θ)).im = ∫ θ in S, (G (circleMap 0 (r n) θ)).im :=
        (integral_im (𝕜 := ℂ) (hci.integrableOn_Ioc)).symm
      rw [e2, smul_eq_mul] at e
      rw [← e, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
    rw [h2]
    have hN : IntegrableOn (fun θ => (near p δ).indicator (fun _ => Real.pi) θ) S :=
      (integrable_const Real.pi).indicator (near_meas p δ)
    have hF : IntegrableOn (f n) S := (hcont n).integrableOn_Ioc.indicator (near_meas p δ).compl
    have h3 : ∫ θ in S, (near p δ).indicator (fun _ => Real.pi) θ = Real.pi * volume.real (near p δ) := by
      have e : near p δ ∩ S = near p δ := inter_eq_left.2 inter_subset_left
      rw [integral_indicator (near_meas p δ), setIntegral_const, smul_eq_mul, mul_comm, measureReal_def,
        Measure.restrict_apply (near_meas p δ), e, measureReal_def]
    rw [← h3, ← integral_add hN hF]
    refine integral_mono (hcont n).integrableOn_Ioc (hN.add hF) fun θ => ?_
    by_cases h : θ ∈ near p δ
    · have h' : θ ∉ (near p δ)ᶜ := fun k => k h
      simp only [f, indicator_of_mem h, indicator_of_notMem h', add_zero]
      exact (hb _ (hmem n θ)).2
    · simp only [f, indicator_of_notMem h, indicator_of_mem (show θ ∈ (near p δ)ᶜ from h), zero_add]; exact le_rfl
  have h4 := ge_of_tendsto (hf.const_add (Real.pi * volume.real (near p δ))) (Eventually.of_forall hle)
  rw [add_zero] at h4
  have := Real.pi_pos
  rw [le_div_iff₀ two_pos]
  nlinarith

theorem small_im {p w : ℂ} (hw : ‖w‖ < 1) {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ G : ℂ → ℂ,
    DifferentiableOn ℂ G (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (G z).im ∧ (G z).im ≤ Real.pi) →
    (∀ q : ℂ, ‖q‖ = 1 → δ ≤ dist q p → Tendsto (fun z => (G z).im) (𝓝[ball 0 1] q) (𝓝 0)) →
    (G w).im < η := by
  obtain ⟨c, hc, h⟩ := IGBlueprint.Lib.N25_6Fin.harnack_chain isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    (mem_ball_zero_iff.2 hw) (mem_ball_self one_pos)
  obtain ⟨δ, hδ, hs⟩ := near_small p (mul_pos hc hη)
  refine ⟨δ, hδ, fun G hd hb hl => ?_⟩
  have h1 := h G hd fun v hv => (hb v hv).1
  have h2 := im_centre hd hb hl
  have h3 : (0 : ℝ) ≤ volume.real (near p δ) := measureReal_nonneg
  exact lt_of_mul_lt_mul_left (h1.trans_lt (by linarith : (G 0).im < c * η)) hc.le

end CriticalFK.P100
#print axioms CriticalFK.P100.small_im
