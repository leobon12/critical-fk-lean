import CriticalFK.S06StatementsAuxiliary
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz

/-! P120: the two moduli of Section 4.7. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P120

theorem U4_7_measure_modulus_of : CriticalFK.S06.U4_7_measure_modulus := by
  intro E _ _ _ _ μ ν hμ hν ε hε
  have key : ∃ r > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ (univ : Set E),
      (μ n : Measure E) (Metric.closedBall x r) < ENNReal.ofReal ε := by
    refine isCompact_univ.induction_on
      (p := fun S : Set E => ∃ r > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S,
        (μ n : Measure E) (Metric.closedBall x r) < ENNReal.ofReal ε) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, 0, fun _ _ _ h => h.elim⟩
    · rintro S T hST ⟨r, hr, N, h⟩
      exact ⟨r, hr, N, fun n hn x hx => h n hn x (hST hx)⟩
    · rintro S T ⟨r, hr, N, h⟩ ⟨r', hr', N', h'⟩
      refine ⟨min r r', lt_min hr hr', max N N', fun n hn x hx => ?_⟩
      rcases hx with hx | hx
      · exact (measure_mono (Metric.closedBall_subset_closedBall (min_le_left _ _))).trans_lt
          (h n (le_of_max_le_left hn) x hx)
      · exact (measure_mono (Metric.closedBall_subset_closedBall (min_le_right _ _))).trans_lt
          (h' n (le_of_max_le_right hn) x hx)
    · intro x _
      have ht : Tendsto (fun r : ℝ => (ν : Measure E) (Metric.closedBall x r)) (𝓝[>] 0)
          (𝓝 ((ν : Measure E) {x})) := by
        have := tendsto_measure_biInter_gt (μ := (ν : Measure E))
          (s := fun r : ℝ => Metric.closedBall x r) (a := 0)
          (fun r _ => Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
          (fun i j _ hij => Metric.closedBall_subset_closedBall hij)
          ⟨1, one_pos, measure_ne_top _ _⟩
        have he : (⋂ r > (0 : ℝ), Metric.closedBall x r) = {x} := by
          ext y
          simp only [mem_iInter, Metric.mem_closedBall, mem_singleton_iff]
          constructor
          · intro h
            exact dist_le_zero.mp (le_of_forall_gt_imp_ge_of_dense h)
          · rintro rfl r hr
            simpa using hr.le
        rwa [he] at this
      rw [hν x] at ht
      have hlt := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).and self_mem_nhdsWithin
      obtain ⟨R, hR, hR0⟩ := hlt.exists
      have hR0 : 0 < R := hR0
      have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ
        (Metric.isClosed_closedBall (x := x) (ε := R))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt (hls.trans_lt hR))
      refine ⟨Metric.closedBall x (R / 2),
        mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x (half_pos hR0)),
        R / 2, half_pos hR0, N, fun n hn y hy => ?_⟩
      refine (measure_mono (Metric.closedBall_subset_closedBall' ?_)).trans_lt (hN n hn)
      have := Metric.mem_closedBall.mp hy
      linarith
  obtain ⟨r, hr, N, h⟩ := key
  exact ⟨r, hr, N, fun n hn x => h n hn x (mem_univ x)⟩

/-- Barrier estimate: a boundary modulus at scale `δ` passes to the interior with the
harmonic barrier `1 - Re (conj a * z)`, which equals `|z-a|^2/2` on the circle. -/
theorem boundary_barrier {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F (Metric.ball 0 1)) (hc : ContinuousOn F (Metric.closedBall 0 1))
    (hm : MapsTo F (Metric.closedBall 0 1) (Metric.closedBall 0 1))
    {a : ℂ} (ha : ‖a‖ = 1)
    (hb : ∀ u ∈ Metric.sphere (0 : ℂ) 1, dist u a ≤ δ → dist (F u) (F a) ≤ η)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    dist (F z) (F a) ≤ η + 4 / δ ^ 2 * dist z a := by
  have hF : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ‖F w‖ ≤ 1 := fun w hw => by simpa using hm hw
  have ha' : a ∈ Metric.closedBall (0 : ℂ) 1 := by simp [ha]
  obtain ⟨c, hc1, hcz⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c * (F z - F a) = (‖F z - F a‖ : ℂ) := by
    by_cases h0 : F z - F a = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · have hn : (‖F z - F a‖ : ℂ) ≠ 0 := by simpa using h0
      refine ⟨(‖F z - F a‖ : ℂ) / (F z - F a), ?_, div_mul_cancel₀ _ h0⟩
      rw [norm_div]; simp only [Complex.norm_real, norm_norm]
      exact div_self (norm_ne_zero_iff.mpr h0)
  set K : ℝ := 4 / δ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  let H : ℂ → ℂ := fun w => c * (F w - F a) - (η : ℂ) - (K : ℂ) * (1 - (starRingEnd ℂ) a * w)
  have hre : ∀ w, (H w).re = (c * (F w - F a)).re - η - K * (1 - ((starRingEnd ℂ) a * w).re) := by
    intro w
    simp only [H, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.one_re]
  have hdc : DiffContOnCl ℂ (fun w => Complex.exp (H w)) (Metric.ball 0 1) := by
    constructor
    · exact (((((hd.sub_const _).const_mul c).sub_const _).sub
        (((differentiableOn_id.const_mul _).const_sub 1).const_mul (K : ℂ)))).cexp
    · rw [closure_ball (0 : ℂ) one_ne_zero]
      exact Complex.continuous_exp.comp_continuousOn
        (((continuousOn_const.mul (hc.sub continuousOn_const)).sub continuousOn_const).sub
          (by fun_prop))
  have hle : ‖Complex.exp (H z)‖ ≤ 1 := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc ?_
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    have hw1 : ‖w‖ = 1 := by simpa using hw
    rw [Complex.norm_exp, Real.exp_le_one_iff, hre]
    have h1 : (c * (F w - F a)).re ≤ dist (F w) (F a) := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, hc1, one_mul, dist_eq_norm]
    have h2 : 1 - ((starRingEnd ℂ) a * w).re = dist w a ^ 2 / 2 := by
      have e1 : ‖w‖ ^ 2 = 1 := by rw [hw1]; norm_num
      have e2 : ‖a‖ ^ 2 = 1 := by rw [ha]; norm_num
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at e1 e2
      rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
      linarith
    rw [h2]
    by_cases hwa : dist w a ≤ δ
    · have := hb w hw hwa
      have : 0 ≤ K * (dist w a ^ 2 / 2) := by positivity
      linarith
    · push Not at hwa
      have h3 : dist (F w) (F a) ≤ 2 := by
        rw [dist_eq_norm]
        have := norm_sub_le (F w) (F a)
        have := hF w (by simp [hw1]); have := hF a ha'
        linarith
      have h4 : 2 ≤ K * (dist w a ^ 2 / 2) := by
        rw [hK, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      linarith
  rw [Complex.norm_exp, Real.exp_le_one_iff, hre, hcz, Complex.ofReal_re, ← dist_eq_norm] at hle
  have h5 : 1 - ((starRingEnd ℂ) a * z).re ≤ dist z a := by
    have e2 : ‖a‖ ^ 2 = 1 := by rw [ha]; norm_num
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at e2
    have : 1 - ((starRingEnd ℂ) a * z).re = ((starRingEnd ℂ) a * (a - z)).re := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
      linarith
    rw [this]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, ha, one_mul, dist_comm, dist_eq_norm]
  have := mul_le_mul_of_nonneg_left h5 hK0
  linarith

theorem U4_7_analytic_modulus_of : CriticalFK.S06.U4_7_analytic_modulus := by
  intro ε hε δ hδ
  set K : ℝ := 4 / δ ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set η : ℝ := min (1 / 2) (ε / (8 * K)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hηK : K * η ≤ ε / 8 := by
    have : η ≤ ε / (8 * K) := min_le_right _ _
    calc K * η ≤ K * (ε / (8 * K)) := mul_le_mul_of_nonneg_left this hK0.le
      _ = ε / 8 := by field_simp
  refine ⟨min (η / 2) (ε * η / 3), lt_min (by positivity) (by positivity), ?_⟩
  intro F hd hc hm hb u hu v hv huv
  have huv1 : dist u v ≤ η / 2 := huv.trans (min_le_left _ _)
  have huv2 : dist u v ≤ ε * η / 3 := huv.trans (min_le_right _ _)
  have hu1 : ‖u‖ ≤ 1 := by simpa using hu
  by_cases hnear : 1 - η ≤ ‖u‖
  · have hu0 : 0 < ‖u‖ := by linarith
    set a : ℂ := u / (‖u‖ : ℂ) with hadef
    have ha : ‖a‖ = 1 := by
      rw [hadef, norm_div]; simp only [Complex.norm_real, norm_norm]; exact div_self hu0.ne'
    have hua : dist u a ≤ η := by
      have hne : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
      have : u - a = ((‖u‖ - 1 : ℝ) : ℂ) * a := by
        rw [hadef]; push_cast; field_simp
      rw [dist_eq_norm, this, norm_mul, ha, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_le]
      constructor <;> linarith
    have hva : dist v a ≤ 2 * η := by
      have := dist_triangle v u a
      rw [dist_comm v u] at this
      linarith
    have hs : a ∈ Metric.sphere (0 : ℂ) 1 := by simpa using ha
    have hbb := fun w hw => hb w hw a hs
    have h1 := boundary_barrier hδ (by positivity : (0 : ℝ) ≤ ε / 4) hd hc hm ha hbb hu
    have h2 := boundary_barrier hδ (by positivity : (0 : ℝ) ≤ ε / 4) hd hc hm ha hbb hv
    have h3 := dist_triangle_right (F u) (F v) (F a)
    have h4 := mul_le_mul_of_nonneg_left hua hK0.le
    have h5 := mul_le_mul_of_nonneg_left hva hK0.le
    linarith
  · push Not at hnear
    have hsub : Metric.ball u η ⊆ Metric.ball 0 1 := by
      apply Metric.ball_subset_ball'
      rw [dist_zero_right]; linarith
    have hmaps : MapsTo F (Metric.ball u η) (Metric.ball (F u) 3) := by
      intro w hw
      have h1 : ‖F w‖ ≤ 1 := by simpa using hm (Metric.ball_subset_closedBall (hsub hw))
      have h2 : ‖F u‖ ≤ 1 := by simpa using hm hu
      rw [Metric.mem_ball, dist_eq_norm]
      have := norm_sub_le (F w) (F u)
      linarith
    have hvb : v ∈ Metric.ball u η := by
      rw [Metric.mem_ball, dist_comm]; linarith
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd.mono hsub)
      (hmaps.mono_right Metric.ball_subset_closedBall) hvb
    rw [dist_comm (F u)]
    refine this.trans ?_
    rw [dist_comm v u]
    calc 3 / η * dist u v ≤ 3 / η * (ε * η / 3) :=
          mul_le_mul_of_nonneg_left huv2 (by positivity)
      _ = ε := by field_simp

end CriticalFK.P120
