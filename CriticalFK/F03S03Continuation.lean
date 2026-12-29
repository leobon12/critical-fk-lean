import CriticalFK.F03S03Elliptic
import CriticalFK.F03S03DiskSeries
import CriticalFK.F03MomentSingularEstimate
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma S03_momentContinuation_real (h : S03.E3_5) :
    ∃ R : ℝ, 0 < R ∧ ∀ δ : ℝ, 0 < δ → δ < R →
      momentContinuation (δ : ℂ) = S03.G (1-(δ:ℂ)) := by
  obtain ⟨R₁, hR₁, hpositive⟩ := singularInverse_positive
  have hε : 0 < π/2 := half_pos pi_pos
  have hεπ : π/2 < π := by linarith [pi_pos]
  obtain ⟨R₂, hR₂, hroot⟩ := sector_eventually_radius (singularInverse_eventually_spec hε hεπ)
  refine ⟨min 1 (min R₁ R₂), lt_min zero_lt_one (lt_min hR₁ hR₂), fun δ hδ hR => ?_⟩
  have hδ1 : δ < 1 := hR.trans_le (min_le_left _ _)
  have hδR₁ := hR.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδR₂ := hR.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hx := S03_sqrt_parameter_mem hδ hδ1
  have ha := S03_actual_of_elliptic h hx.1 hx.2
  have hz : (δ : ℂ) ∈ smallSector (π/2) R₂ := by
    refine ⟨positiveReal_sector hεπ hδ, ?_⟩
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hδ] using hδR₂
  rw [momentContinuation_real ha.A_pos ha.lt (P77.c_pos hx.1) ha.mean ha.norm
    hδ1 (S03_c_sqrt_parameter_sq hδ1) (hroot _ hz) (hpositive δ hδ hδR₁),
    ← ha.moments 2]
  simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
    (S03_G_real (sub_pos.mpr hδ1).le).symm

lemma S03_momentContinuation_holomorphic :
    ∀ ε : ℝ, 0 < ε → ε < π → ∃ R : ℝ, 0 < R ∧
      DifferentiableOn ℂ momentContinuation (smallSector ε R) := by
  intro ε hε hεπ
  obtain ⟨R, hR, hh⟩ := sector_eventually_radius
    (momentContinuation_eventually_derivatives hε hεπ)
  exact ⟨R, hR, fun z hz => (hh z hz).1.differentiableAt.differentiableWithinAt⟩

/-- The lens inside the unit disk approaches the singularity through a
fixed right sector, where the explicitly glued continuation is holomorphic. -/
lemma S03_lens_subset_sector {R : ℝ} :
    Metric.ball (1:ℂ) 1 ∩ Metric.ball 0 R ⊆ smallSector (π/3) R := by
  intro z hz
  have hdist : ‖1-z‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm,
    norm_sub_rev] using hz.1
  have hre : 0 < z.re := by
    have hh := (Complex.re_le_norm (1-z)).trans_lt hdist
    simp only [Complex.sub_re, Complex.one_re] at hh
    linarith
  have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  refine ⟨⟨?_, ?_⟩, hz.2⟩
  · intro he
    rw [he, Complex.zero_re] at hre
    exact (lt_irrefl _ hre).elim
  · linarith [pi_pos]

lemma S03_continuation_agrees (h : S03.E3_5) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, ‖z‖ < 1 → ‖1-z‖ < R →
      momentContinuation (1-z) = S03.G z := by
  obtain ⟨R₀, hR₀, hreal⟩ := S03_momentContinuation_real h
  obtain ⟨R₁, hR₁, hhol⟩ := S03_momentContinuation_holomorphic (π/3)
    (by positivity) (by linarith [pi_pos])
  let R := min 1 (min R₀ R₁)
  have hR : 0 < R := lt_min zero_lt_one (lt_min hR₀ hR₁)
  have hR1 : R ≤ 1 := min_le_left _ _
  have hR0 : R ≤ R₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hRR : R ≤ R₁ := (min_le_right _ _).trans (min_le_right _ _)
  let U := Metric.ball (1:ℂ) 1 ∩ Metric.ball 0 R
  have hopen : IsOpen U := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hconn : IsPreconnected U :=
    ((convex_ball (1:ℂ) 1).inter (convex_ball (0:ℂ) R)).isPreconnected
  have hsub : U ⊆ smallSector (π/3) R₁ := by
    intro z hz
    exact S03_lens_subset_sector ⟨hz.1, Metric.ball_subset_ball hRR hz.2⟩
  have hH : AnalyticOnNhd ℂ momentContinuation U := (hhol.mono hsub).analyticOnNhd hopen
  have hG : AnalyticOnNhd ℂ (fun δ => S03.G (1-δ)) U := by
    apply DifferentiableOn.analyticOnNhd _ hopen
    intro z hz
    have hzG : 1-z ∈ Metric.ball (0:ℂ) 1 := by
      simpa only [Metric.mem_ball, dist_eq_norm, sub_zero, norm_sub_rev] using hz.1
    exact ((S03_G_differentiable h).differentiableAt
      (Metric.isOpen_ball.mem_nhds hzG)).comp z ((differentiableAt_const (1:ℂ)).sub differentiableAt_id)
      |>.differentiableWithinAt
  let d := R/2
  have hd : 0 < d := half_pos hR
  have hdR : d < R := half_lt_self hR
  have hd1 : d < 1 := hdR.trans_le hR1
  have hbase : (d:ℂ) ∈ U := by
    constructor
    · simp only [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_neg (sub_neg.mpr hd1)]
      linarith
    · simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hd] using hdR
  have hclosure : (d:ℂ) ∈ closure
      ({z : ℂ | momentContinuation z = S03.G (1-z)} \ {(d:ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro e he
    let t := min (e/2) ((R-d)/2)
    have ht : 0 < t := lt_min (half_pos he) (half_pos (sub_pos.mpr hdR))
    have hte : t < e := (min_le_left _ _).trans_lt (half_lt_self he)
    have hdt : d+t < R := by have := min_le_right (e/2) ((R-d)/2); dsimp [t]; linarith
    refine ⟨((d+t:ℝ):ℂ), ⟨hreal (d+t) (by linarith) (hdt.trans_le hR0), ?_⟩, ?_⟩
    · simp only [mem_singleton_iff, Complex.ofReal_inj]
      linarith
    · simp only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [show d-(d+t) = -t by ring, abs_neg, abs_of_pos ht]
      exact hte
  have heq := hH.eqOn_of_preconnected_of_mem_closure hG hconn hbase hclosure
  refine ⟨R, hR, fun z hz hzR => ?_⟩
  have hmem : 1-z ∈ U := by
    constructor
    · simpa only [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hz
    · simpa only [Metric.mem_ball, dist_zero_right] using hzR
  simpa only [sub_sub_cancel] using heq hmem

/-- The continuation is of the actual even disk series, and its second
derivative has the uniform sector equivalent required in (3.6). -/
theorem E3_6_of (h : S03.E3_5) : S03.E3_6 :=
  ⟨momentContinuation, ⟨S03_momentContinuation_holomorphic, S03_continuation_agrees h⟩,
    momentContinuation_second_equivalent⟩

end CriticalFK.F03
