import CriticalFK.P25DiscGreen

/-! P25: the defects `1 - |ψ|^(2N)` of a univalent self-map of the disc and their Poisson integrals. -/
noncomputable section
open Set Filter Topology Metric Complex Real MeasureTheory
open scoped ENNReal
namespace CriticalFK.P25.Disc
variable {ψ : ℂ → ℂ}

/-- The defect of the power `N` of the map. -/
def dft (ψ : ℂ → ℂ) (N : ℕ) (w : ℂ) : ℝ := 1 - (‖ψ w‖ ^ 2) ^ N

theorem dft_cont (hd : DifferentiableOn ℂ ψ (ball 0 1)) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) (N : ℕ) :
    ContinuousOn (dft ψ N) (sphere 0 |r|) := by
  have hsb : sphere (0 : ℂ) |r| ⊆ ball 0 1 := fun w hw => by
    rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hw
    rw [mem_ball_zero_iff, hw]; exact hr
  exact continuousOn_const.sub (((hd.continuousOn.mono hsb).norm.pow 2).pow N)

theorem dft_mem (hm : MapsTo ψ (ball 0 1) (ball 0 1)) {w : ℂ} (hw : ‖w‖ < 1) (N : ℕ) :
    0 ≤ dft ψ N w ∧ dft ψ N w ≤ 1 := by
  have h : ‖ψ w‖ < 1 := by simpa using hm (show w ∈ ball (0 : ℂ) 1 by simpa using hw)
  have h1 : (‖ψ w‖ ^ 2) ^ N ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith [norm_nonneg (ψ w)])
  have h2 : 0 ≤ (‖ψ w‖ ^ 2) ^ N := by positivity
  constructor <;> simp only [dft] <;> linarith

theorem dft_mono (hm : MapsTo ψ (ball 0 1) (ball 0 1)) {w : ℂ} (hw : ‖w‖ < 1) {N M : ℕ}
    (h : N ≤ M) : dft ψ N w ≤ dft ψ M w := by
  have h0 : ‖ψ w‖ < 1 := by simpa using hm (show w ∈ ball (0 : ℂ) 1 by simpa using hw)
  have := pow_le_pow_of_le_one (a := ‖ψ w‖ ^ 2) (by positivity)
    (by nlinarith [norm_nonneg (ψ w)]) h
  simp only [dft]; linarith

/-- The Poisson integral of the defect lies below the defect. -/
theorem pois_dft_le (hd : DifferentiableOn ℂ ψ (ball 0 1)) {x : ℂ} {r : ℝ} (hx : ‖x‖ < r)
    (hr : r < 1) (N : ℕ) : pois r (dft ψ N) x ≤ dft ψ N x := by
  have hr0 : 0 < r := (norm_nonneg x).trans_lt hx
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
  have hf : DiffContOnCl ℂ (fun w => ψ w ^ N) (ball 0 r) :=
    DifferentiableOn.diffContOnCl_ball (U := ball 0 1) (hd.pow N) hsub
  have h := sq_le_pois hx hf
  have hsb : sphere (0 : ℂ) |r| ⊆ ball 0 1 := by
    rw [abs_of_pos hr0]; exact sphere_subset_closedBall.trans hsub
  have hc : ContinuousOn (fun w => (‖ψ w‖ ^ 2) ^ N) (sphere 0 |r|) :=
    ((hd.continuousOn.mono hsb).norm.pow 2).pow N
  have e : ∀ w, ‖ψ w ^ N‖ ^ 2 = (‖ψ w‖ ^ 2) ^ N := fun w => by rw [norm_pow]; ring
  simp only [e] at h
  have h2 : pois r (dft ψ N) x = 1 - pois r (fun w => (‖ψ w‖ ^ 2) ^ N) x := by
    have := pois_sub hx (continuousOn_const (c := (1 : ℝ))) hc
    rwa [pois_const hx] at this
  rw [h2, dft]; linarith

/-- At a point of small hyperbolic derivative the Poisson integrals of the defects stay large. -/
theorem pois_dft_ge (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hi : InjOn ψ (ball 0 1))
    (hm : MapsTo ψ (ball 0 1) (ball 0 1)) {x : ℂ} (hx : ‖x‖ < 1) {c η : ℝ} (hc : 0 < c)
    (hη : 0 < η) (h1 : c ≤ hyp ψ x) (h2 : hyp ψ x ≤ 1 - η) :
    ∃ N₁ : ℕ, ∃ R < 1, ∀ N ≥ N₁, ∀ r, R < r → r < 1 →
      η * (c / 96) ^ 2 / 2 ≤ pois r (dft ψ N) x := by
  obtain ⟨R, hR, hsep⟩ := sep hd hi hm hx hc h1
  set κ : ℝ := c / 96 with hκ
  have hκ0 : 0 < κ := by positivity
  have hxb : x ∈ ball (0 : ℂ) 1 := by simpa using hx
  have ha : ‖ψ x‖ < 1 := by simpa using hm hxb
  have ha2 : 0 < 1 - ‖ψ x‖ ^ 2 := by nlinarith [norm_nonneg (ψ x)]
  set A : ℝ := 4 / (1 - ‖ψ x‖ ^ 2) with hA
  have hA0 : 0 < A := by positivity
  set s : ℝ := min (1 / 2) (η * κ ^ 2 / A) with hs
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hAs : A * s ≤ η * κ ^ 2 := by
    calc A * s ≤ A * (η * κ ^ 2 / A) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num)
    (show 1 - s < 1 by linarith)
  refine ⟨max N₁ 1, max R ‖x‖, max_lt hR hx, fun N hN r hr hr1 => ?_⟩
  have hNN : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN0 : N ≠ 0 := by have := (le_max_right _ _).trans hN; omega
  have hxr : ‖x‖ < r := (le_max_right _ _).trans_lt hr
  have hr0 : 0 < r := (norm_nonneg x).trans_lt hxr
  have hlog : η ≤ -Real.log (hyp ψ x) := by
    have := Real.log_le_sub_one_of_pos (hc.trans_le h1); linarith
  have hG := neg_log_hyp_le hd hi hm hxr hr1 hκ0 fun w hw =>
    hsep w (by rw [hw]; exact ((le_max_left _ _).trans_lt hr).le) (by rw [hw]; exact hr1)
  have hpw : (1 - s) ^ N ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by linarith) (by linarith) hNN).trans hN₁.le
  set b : ℝ := (1 - (1 - s) ^ N)⁻¹ with hb
  have hb0 : 0 ≤ b := by rw [hb]; apply inv_nonneg.2; linarith
  have hb2 : b ≤ 2 := by
    rw [hb]
    calc _ ≤ (1 / 2 : ℝ)⁻¹ := by apply inv_anti₀ <;> linarith
      _ = 2 := by norm_num
  have hsphn : ∀ w ∈ sphere (0 : ℂ) |r|, ‖w‖ = r := fun w hw => by
    rwa [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hw
  have hsb : sphere (0 : ℂ) |r| ⊆ ball 0 1 := fun w hw => by
    rw [mem_ball_zero_iff, hsphn w hw]; exact hr1
  have hψ1 : ∀ w ∈ sphere (0 : ℂ) |r|, ‖ψ w‖ < 1 := fun w hw => by simpa using hm (hsb hw)
  have hdc := dft_cont hd hr0 hr1 N
  have hqc : ContinuousOn (fun w => (1 - ‖quo (ψ x) (ψ w)‖ ^ 2) / (2 * κ ^ 2)) (sphere 0 |r|) := by
    have : ContinuousOn (fun w => quo (ψ x) (ψ w)) (sphere 0 |r|) := by
      have h1 : ContinuousOn ψ (sphere 0 |r|) := hd.continuousOn.mono hsb
      exact (h1.sub continuousOn_const).div (continuousOn_const.sub (continuousOn_const.mul h1))
        fun w hw => den_ne ha (hψ1 w hw).le
    fun_prop
  have hle : pois r (fun w => (1 - ‖quo (ψ x) (ψ w)‖ ^ 2) / (2 * κ ^ 2)) x ≤
      pois r (fun w => (2 * κ ^ 2)⁻¹ * (A * s) + ((2 * κ ^ 2)⁻¹ * b) * dft ψ N w) x := by
    refine pois_mono hxr hqc (continuousOn_const.add (continuousOn_const.mul hdc)) fun w hw => ?_
    have h3 := hψ1 w hw
    have h4 : 1 - ‖quo (ψ x) (ψ w)‖ ^ 2 ≤ A * (1 - ‖ψ w‖ ^ 2) := by
      have := one_sub_sq_le ha h3.le
      rw [hA]; calc _ ≤ _ := this
        _ = _ := by ring
    have h5 := cut_le hN0 (sq_nonneg ‖ψ w‖) (by nlinarith [norm_nonneg (ψ w)]) hs0
      (show s < 1 by linarith) hA0.le (u := 1 - ‖quo (ψ x) (ψ w)‖ ^ 2)
      (by nlinarith [sq_nonneg ‖quo (ψ x) (ψ w)‖]) h4
    rw [div_eq_inv_mul, mul_assoc, ← mul_add]
    gcongr
    exact h5
  have e1 := pois_add hxr (f := fun _ => (2 * κ ^ 2)⁻¹ * (A * s))
    (g := fun w => ((2 * κ ^ 2)⁻¹ * b) * dft ψ N w) continuousOn_const
    (continuousOn_const.mul hdc)
  have e2 := pois_mul (r := r) (x := x) ((2 * κ ^ 2)⁻¹ * b) (dft ψ N)
  rw [e1, pois_const hxr, e2] at hle
  have hU0 : 0 ≤ pois r (dft ψ N) x := by
    have := pois_mono hxr (continuousOn_const (c := (0 : ℝ))) hdc fun w hw =>
      (dft_mem hm (by rw [hsphn w hw]; exact hr1) N).1
    rwa [pois_const hxr] at this
  have h6 := hlog.trans (hG.trans hle)
  have h7 : (2 * κ ^ 2) * η ≤ A * s + b * pois r (dft ψ N) x := by
    have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * κ ^ 2 by positivity)
    have h9 : (2 * κ ^ 2) * ((2 * κ ^ 2)⁻¹ * (A * s) + (2 * κ ^ 2)⁻¹ * b * pois r (dft ψ N) x) =
        A * s + b * pois r (dft ψ N) x := by field_simp
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hb2 hU0]

/-- The circle means of the defects stop growing with the power. -/
theorem exists_stable (hd : DifferentiableOn ℂ ψ (ball 0 1))
    (hm : MapsTo ψ (ball 0 1) (ball 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ R < 1, ∃ r, R < r ∧ r < 1 ∧
      circleAverage (dft ψ N) 0 r - circleAverage (dft ψ N₀) 0 r ≤ ε := by
  by_contra! hcon
  have key : ∀ k : ℕ, ∃ N : ℕ, ∃ R < 1, ∀ r, R < r → r < 1 →
      k * ε ≤ circleAverage (dft ψ N) 0 r := by
    have hmem : ∀ N : ℕ, ∀ r, 0 < r → r < 1 → 0 ≤ circleAverage (dft ψ N) 0 r := by
      intro N r h0 h1
      exact circleAverage_nonneg_of_nonneg fun w hw => (dft_mem hm (by
        rw [mem_sphere_zero_iff_norm, abs_of_pos h0] at hw; rw [hw]; exact h1) N).1
    intro k
    induction k with
    | zero => exact ⟨0, 0, one_pos, fun r h0 h1 => by simpa using hmem 0 r h0 h1⟩
    | succ k ih =>
      obtain ⟨N, R, hR, h⟩ := ih
      obtain ⟨M, -, R', hR', h'⟩ := hcon N
      refine ⟨M, max R R', max_lt hR hR', fun r hr hr1 => ?_⟩
      have h1 := h r ((le_max_left _ _).trans_lt hr) hr1
      have h2 := h' r ((le_max_right _ _).trans_lt hr) hr1
      push_cast; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, R, hR, h⟩ := key k
  obtain ⟨r, hr, hr1⟩ := exists_between (max_lt hR one_pos)
  have hr0 : 0 < r := (le_max_right _ _).trans_lt hr
  have h1 := h r ((le_max_left _ _).trans_lt hr) hr1
  have h2 : circleAverage (dft ψ N) 0 r ≤ 1 :=
    circleAverage_mono_on_of_le_circle (dft_cont hd hr0 hr1 N).circleIntegrable' fun w hw =>
      (dft_mem hm (by rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hw; rw [hw]; exact hr1) N).2
  rw [div_lt_iff₀ hε] at hk
  linarith

end CriticalFK.P25.Disc
