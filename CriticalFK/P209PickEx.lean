import CriticalFK.P209Pick

/-! P209: good tests exist at a point of a loop which can be seen from a rational point. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open LQGMetric
namespace CriticalFK.P209
open S10

theorem isPreconnected_trace (a : ST3.Loop) : IsPreconnected a.trace :=
  isPreconnected_range (Quot.out a : ST3.ParametrizedLoop).continuous

/-- A loop with a point in the ball of radius `r` and a point outside meets the circle. -/
theorem trace_hits {a : ST3.Loop} {z x : ℂ} {y : Sph} {r : ℝ} (hx : pt x ∈ a.trace)
    (hxr : dist x z < r) (hy : y ∈ a.trace) (hyr : y ∉ pt '' closedBall z r) :
    ∃ w ∈ sphere z r, w ∈ P39.planeTrace a := by
  by_contra hn
  push Not at hn
  have hO1 : IsOpen (pt '' ball z r) := hcoe.isOpenMap _ isOpen_ball
  have hO2 : IsOpen (pt '' closedBall z r)ᶜ :=
    ((isCompact_closedBall z r).image hcoe.continuous).isClosed.isOpen_compl
  obtain ⟨u, -, hu1, hu2⟩ := isPreconnected_trace a _ _ hO1 hO2 (fun u hu => by
    by_cases h : u ∈ pt '' closedBall z r
    · obtain ⟨w, hw, rfl⟩ := h
      refine Or.inl ⟨w, ?_, rfl⟩
      exact mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 hw) fun he => hn w (mem_sphere.2 he) hu)
    · exact Or.inr h) ⟨pt x, hx, x, mem_ball.2 hxr, rfl⟩ ⟨y, hy, hyr⟩
  exact hu2 (image_mono ball_subset_closedBall hu1)

theorem exists_good (n : ℕ) {f : Frame} {a : ST3.Loop} (hnt : a.trace.Nontrivial) {z : ℂ}
    (hz : z ∈ P39.planeTrace a) (hzB : z ∈ f.B) (hqz : 0 < dist f.q z)
    (hball : ball f.q (dist f.q z) ⊆ (P39.planeTrace a)ᶜ ∩ f.B) : ∃ j, Good n f a j := by
  set R := dist f.q z
  obtain ⟨y, hy, hyz⟩ := hnt.exists_ne (pt z)
  -- a radius such that everything happens in the frame and `y` is outside
  obtain ⟨ρ, hρ, hρB, hρy⟩ : ∃ ρ > 0, closedBall z ρ ⊆ f.B ∧ y ∉ pt '' closedBall z ρ := by
    obtain ⟨ρ₁, h1, h2⟩ := Metric.isOpen_iff.1 (isOpen_ball : IsOpen f.B) z hzB
    obtain ⟨ρ₂, h3, h4⟩ : ∃ ρ₂ > 0, y ∉ pt '' closedBall z ρ₂ := by
      cases y using OnePoint.rec with
      | infty => exact ⟨1, one_pos, by rintro ⟨w, -, h⟩; exact OnePoint.coe_ne_infty w h⟩
      | coe w =>
        have hwz : 0 < dist w z := dist_pos.2 fun h => hyz (h ▸ rfl)
        refine ⟨dist w z / 2, by positivity, ?_⟩
        rintro ⟨w', hw', h⟩
        have h5 : w' = w := hcoe.injective h
        rw [h5, mem_closedBall] at hw'; linarith
    refine ⟨min (ρ₁ / 2) ρ₂, by positivity, fun w hw => h2 ?_, fun h => h4 ?_⟩
    · have := (mem_closedBall.1 hw).trans (min_le_left _ _)
      rw [mem_ball]; linarith
    · exact image_mono (closedBall_subset_closedBall (min_le_right _ _)) h
  have hb₀ : 0 < min (ρ / 2) (R / 4) := by positivity
  obtain ⟨b, hb0, hb1⟩ := exists_rat_btwn hb₀
  have hbρ : (b : ℝ) < ρ / 2 := hb1.trans_le (min_le_left _ _)
  have hbR : (b : ℝ) < R / 4 := hb1.trans_le (min_le_right _ _)
  set Λ := lowK * 4 ^ n
  have hΛ : 0 < Λ := mul_pos lowK_pos (by positivity)
  obtain ⟨c, hc0, hc1⟩ := exists_rat_btwn (show 0 < (b : ℝ) * Real.exp (-Λ) by positivity)
  have hexp : Real.exp (-Λ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hcb : (c : ℝ) < b := hc1.trans (by nlinarith)
  obtain ⟨z', hz'⟩ := exists_rat_near z (half_pos hc0)
  have hzz : dist z (rc z') < c / 2 := by rw [dist_comm, dist_eq_norm]; exact hz'
  have hlog : Λ ≤ Real.log (b / c) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hc0]
    calc Real.exp Λ * c ≤ Real.exp Λ * (b * Real.exp (-Λ)) :=
          mul_le_mul_of_nonneg_left hc1.le (Real.exp_pos _).le
      _ = b := by rw [Real.exp_neg]; field_simp
  -- the ball around the rational point meets the circles
  have hhit : ∀ s ∈ Ioo (c : ℝ) b, ∃ w ∈ ball f.q R, ‖w - rc z'‖ = s := fun s hs => by
    have h1 : ∃ w ∈ ball f.q R, dist w (rc z') ≤ c := by
      have hcl : z ∈ closure (ball f.q R) := by
        rw [closure_ball _ hqz.ne', mem_closedBall, dist_comm]
      obtain ⟨w, hw, hwz⟩ := Metric.mem_closure_iff.1 hcl _ (half_pos hc0)
      refine ⟨w, hw, ?_⟩
      have := dist_triangle w z (rc z')
      rw [dist_comm] at hwz; linarith
    have h2 : ∃ w ∈ ball f.q R, (b : ℝ) ≤ dist w (rc z') := by
      refine ⟨f.q, mem_ball_self hqz, ?_⟩
      have := dist_triangle f.q (rc z') z
      rw [dist_comm (rc z') z] at this
      have h5 : R ≤ dist f.q (rc z') + dist z (rc z') := this
      linarith
    obtain ⟨w, hw, hwN⟩ := P202.exists_sphere_mem (convex_ball f.q R).isPreconnected h1 h2 hs
    exact ⟨w, hwN, by rw [← dist_eq_norm]; exact mem_sphere.1 hw⟩
  obtain ⟨l, hl1, hl2, hl3⟩ := exists_low isOpen_ball hc0 hcb hhit
  have hsub : ball f.q R ⊆ points (nook f a) :=
    (convex_ball f.q R).isPreconnected.subset_connectedComponentIn (mem_ball_self hqz) hball
  refine ⟨((z', c, b), l), ⟨hc0, hcb, hl1, fun Ω hΩ h1 h2 => (hl3 Ω hΩ h1 h2).trans ?_⟩, ?_,
    hl2.trans hsub, fun r hr hs => ?_⟩
  · rw [div_le_iff₀ (hΛ.trans_le hlog)]
    calc lowK = (1 / 4) ^ n * Λ := by
          show lowK = (1 / 4) ^ n * (lowK * 4 ^ n)
          rw [mul_left_comm, ← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  · intro w hw
    refine hρB (mem_closedBall.2 ?_)
    have h1 : dist w (rc z') ≤ b := mem_closedBall.1 hw
    have := dist_triangle w (rc z') z
    rw [dist_comm (rc z') z] at this; linarith
  · have hr' : (r : ℝ) ∈ Ioo (c : ℝ) b := hr
    obtain ⟨w, hw, hwa⟩ := trace_hits (z := rc z') (r := r) hz (by linarith [hr'.1]) hy fun h => hρy
      (image_mono (fun w hw => by
        have h1 := mem_closedBall.1 hw
        have h2 := dist_triangle w (rc z') z
        rw [dist_comm (rc z') z] at h2
        rw [mem_closedBall]; linarith [hr'.2]) h)
    exact hs hw hwa

end CriticalFK.P209
