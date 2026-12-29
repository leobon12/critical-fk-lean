import CriticalFK.P209Limit
import CriticalFK.P209Arc

/-! P209: U6.2c. Two walls with a common open arc agree inside a small ball. The first good tests
of this ball are then the same for both, so the two side data agree modulo the period. For walls
of opposite parity this is impossible. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
namespace CriticalFK.P209
open S10

theorem common_point {W V : Wall} (hW : W.Valid) (hV : V.Valid) {a : Curve} (ha : a.Simple)
    (h : a.openTrace ⊆ W.loop.trace ∩ V.loop.trace) :
    ∃ (z : ℂ) (ε : ℝ), 0 < ε ∧ z ∈ P39.planeTrace W.loop ∧
      P39.planeTrace W.loop ∩ ball z ε = P39.planeTrace V.loop ∩ ball z ε := by
  obtain ⟨O₁, hO₁, h1, h1'⟩ := arc_open hW.1 ha (h.trans inter_subset_left)
  obtain ⟨O₂, hO₂, h2, h2'⟩ := arc_open hV.1 ha (h.trans inter_subset_right)
  have hO := hO₁.inter hO₂
  have hhalf : (1 / 2 : ℝ) ∈ unitInterval := by constructor <;> norm_num
  have hcont : ContinuousAt a.run (1 / 2) :=
    (run_continuousOn a).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hev := (hcont.eventually (hO.mem_nhds ⟨h1, h2⟩)).and
    (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  -- two parameters; at least one of them is not at the pole
  have hx : ∃ t ∈ Ioo (0 : ℝ) 1, a.run t ∈ O₁ ∩ O₂ ∧ a.run t ≠ pole := by
    have h3 := hball (y := 1 / 2) (by rw [dist_self]; exact hδ)
    have h4 := hball (y := 1 / 2 + δ / 2) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
    by_cases hp : a.run (1 / 2) = pole
    · refine ⟨_, h4.2, h4.1, fun hp' => ?_⟩
      have := ha (Ioo_subset_Icc_self h4.2) (Ioo_subset_Icc_self h3.2) (hp'.trans hp.symm)
      linarith
    · exact ⟨_, h3.2, h3.1, hp⟩
  obtain ⟨t, ht, htO, htp⟩ := hx
  obtain ⟨z, hz⟩ : ∃ z : ℂ, a.run t = pt z := by
    generalize a.run t = y at htp
    cases y using OnePoint.rec with
    | infty => exact (htp rfl).elim
    | coe w => exact ⟨w, rfl⟩
  have hzO : z ∈ pt ⁻¹' (O₁ ∩ O₂) := by show pt z ∈ O₁ ∩ O₂; rw [← hz]; exact htO
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 (hO.preimage hcoe.continuous) z hzO
  refine ⟨z, ε, hε, ?_, ?_⟩
  · show pt z ∈ W.loop.trace; rw [← hz]; exact (h ⟨t, ht, rfl⟩).1
  · ext w
    constructor
    · rintro ⟨hw, hwb⟩; exact ⟨(h (h1' ⟨hw, (hεO hwb).1⟩)).2, hwb⟩
    · rintro ⟨hw, hwb⟩; exact ⟨(h (h2' ⟨hw, (hεO hwb).2⟩)).1, hwb⟩

theorem exists_side {V : Wall} {q : ℂ} (h : pt q ∉ V.loop.trace) : ∃ s, pt q ∈ V.side s := by
  by_cases hl : pt q ∈ V.left
  · exact ⟨.left, hl⟩
  · exact ⟨.right, h, hl⟩

/-- Two walls with equal traces near a point have a pair of sides with equal data modulo the
period. -/
theorem data_eq {J : AuxiliaryField} {W V : Wall} (hW : W.Valid) (LW : Limit J W) (LV : Limit J V)
    {z : ℂ} {ε : ℝ} (hε : 0 < ε) (hz : z ∈ P39.planeTrace W.loop)
    (h : P39.planeTrace W.loop ∩ ball z ε = P39.planeTrace V.loop ∩ ball z ε) :
    ∃ s t, cis (W.datum s) = cis (V.datum t) := by
  -- a rational ball
  obtain ⟨c, hc⟩ := exists_rat_near z (show 0 < ε / 8 by positivity)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have hcz : dist (rc c) z < ε / 8 := by rw [dist_eq_norm]; exact hc
  have hBsub : ball (rc c) r ⊆ ball z ε := ball_subset_ball' (by linarith)
  have hsubB : ball z (ε / 8) ⊆ ball (rc c) r :=
    ball_subset_ball' (by rw [dist_comm] at hcz; linarith)
  -- a rational point of the left side of `W` near `z`
  have hcl : pt z ∈ closure W.left := (wall_sides hW).clA hz
  have hO : IsOpen (pt ⁻¹' W.left ∩ ball z (ε / 16)) :=
    ((wall_sides hW).openA.preimage hcoe.continuous).inter isOpen_ball
  obtain ⟨w, hw⟩ : (pt ⁻¹' W.left ∩ ball z (ε / 16)).Nonempty := by
    obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := mem_closure_iff.1 hcl _
      (hcoe.isOpenMap _ (isOpen_ball (x := z) (ε := ε / 16)))
      ⟨z, mem_ball_self (by positivity), rfl⟩
    exact ⟨x, hy, hx⟩
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO w hw
  obtain ⟨q, hq⟩ := exists_rat_near w hδ
  have hqO : rc q ∈ pt ⁻¹' W.left ∩ ball z (ε / 16) := hδO (by rw [mem_ball, dist_eq_norm]; exact hq)
  let f : Frame := ((c, r), q)
  have hB : f.B = ball (rc c) r := rfl
  have hqf : f.q = rc q := rfl
  have hBeq : P39.planeTrace W.loop ∩ f.B = P39.planeTrace V.loop ∩ f.B := by
    rw [hB, ← inter_eq_self_of_subset_right hBsub, ← inter_assoc, ← inter_assoc, h]
  have hqW : pt f.q ∈ W.side .left := hqO.1
  have hqT : f.q ∉ P39.planeTrace W.loop := side_sub W .left hqW
  have hqz : dist f.q z < ε / 16 := hqO.2
  -- the nearest point of the loop
  have hT : IsClosed (P39.planeTrace W.loop) := (isClosed_trace _).preimage hcoe.continuous
  obtain ⟨z₁, hz₁, hz₁d⟩ := hT.exists_infDist_eq_dist ⟨z, hz⟩ f.q
  have hR : dist f.q z₁ ≤ dist f.q z := by rw [← hz₁d]; exact infDist_le_dist_of_mem hz
  have hR0 : 0 < dist f.q z₁ := dist_pos.2 fun e => hqT (e ▸ hz₁)
  have hz₁B : z₁ ∈ f.B := hsubB (by
    have := dist_triangle z₁ f.q z
    rw [dist_comm z₁ f.q] at this
    rw [mem_ball]; linarith)
  have hball : ball f.q (dist f.q z₁) ⊆ (P39.planeTrace W.loop)ᶜ ∩ f.B := fun u hu => by
    refine ⟨fun hu' => ?_, hsubB ?_⟩
    · have h1 := infDist_le_dist_of_mem (x := f.q) hu'
      rw [hz₁d, dist_comm f.q u] at h1
      exact absurd (mem_ball.1 hu) (not_lt.2 h1)
    · have h1 := mem_ball.1 hu
      have := dist_triangle u f.q z
      rw [mem_ball]; linarith
  have hgood := fun n => exists_first
    (exists_good n (f := f) (simple_trace_nontrivial hW.1) hz₁ hz₁B hR0 hball)
  choose i hi using hgood
  have hqV : pt f.q ∉ V.loop.trace := fun hv => by
    have h1 : f.q ∈ P39.planeTrace V.loop ∩ f.B := ⟨hv, (hball (mem_ball_self hR0)).2⟩
    rw [← hBeq] at h1; exact hqT h1.1
  obtain ⟨t, ht⟩ := exists_side hqV
  exact ⟨.left, t, tendsto_nhds_unique (LW f .left hqW i hi)
    (LV f t ht i fun n => (first_congr hBeq).1 (hi n))⟩

theorem cis_eq_iff {x y : ℝ} (h : cis x = cis y) : ∃ n : ℤ, x = y + n * (2 * Real.pi) := by
  unfold cis at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h1 := congrArg Complex.im hn
  simpa using h1

theorem datum_int (W : Wall) (s : Side) :
    ∃ m : ℤ, (m = W.level + 1 ∨ m = W.level - 1) ∧ W.datum s = m * (Real.pi / 2) := by
  cases s with
  | left => exact ⟨W.level - 1, Or.inr rfl, by
      simp only [Wall.datum, sideHeight, integerHeight, heightGap, Side.sign]; push_cast; ring⟩
  | right => exact ⟨W.level + 1, Or.inl rfl, by
      simp only [Wall.datum, sideHeight, integerHeight, heightGap, Side.sign]; push_cast; ring⟩

theorem data_ne {W V : Wall} (hW : W.level % 2 = 1) (hV : V.level % 2 = 0) (s t : Side) :
    cis (W.datum s) ≠ cis (V.datum t) := by
  intro h
  obtain ⟨n, hn⟩ := cis_eq_iff h
  obtain ⟨k, hk, hk'⟩ := datum_int W s
  obtain ⟨m, hm, hm'⟩ := datum_int V t
  rw [hk', hm'] at hn
  have h1 : (k : ℝ) = m + 4 * n := by
    have hpi := Real.pi_pos
    have h2 : (k - m - 4 * n : ℝ) * (Real.pi / 2) = 0 := by linear_combination hn
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · linarith
  have h2 : k = m + 4 * n := by exact_mod_cast h1
  omega

/-- **U6.2c.** From the signed Palm law and the determination of the walls. -/
theorem U6_2c_of_palm (hb : U6_1b) (hh : U6_1h) : U6_2c := by
  filter_upwards [walls_limit hb hh false, walls_limit hb hh true, (hh false).1.2.2,
    (hh true).1.2.2] with J L0 L1 v0 v1 W V hW hV
  rintro ⟨a, ha, -, h⟩
  obtain ⟨hWv, hWp, -⟩ := v0.1 W hW
  obtain ⟨hVv, hVp, -⟩ := v1.1 V hV
  obtain ⟨z, ε, hε, hz, he⟩ := common_point hWv hVv ha h
  obtain ⟨s, t, hst⟩ := data_eq hWv (L0 W hW) (L1 V hV) hε hz he
  exact data_ne (by simpa [WallParity] using hWp) (by simpa [WallParity] using hVp) s t hst

theorem U6_2c_of (h1 : CriticalFK.S10.U6_1b) (h2 : CriticalFK.S10.U6_1h) : CriticalFK.S10.U6_2c :=
  U6_2c_of_palm h1 h2

end CriticalFK.P209
