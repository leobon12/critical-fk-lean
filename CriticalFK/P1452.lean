import CriticalFK.P1452Meas
import CriticalFK.P1452Det

/-! P1452: `P568.Gap3`, the reference estimate with constants chosen before the compact. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1452
open I01 P568 S15

theorem coarse_lim : Tendsto coarse atTop (𝓝 0) :=
  P348.tend_exp (a := Real.log 2 / 9 / 2) (by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity)

/-- A compact inside a ball stays away from its boundary and from the two marks. -/
theorem room {K : Set ℂ} (hK : MarkFree K) {R : ℝ} (hR : 0 < R) (h : K ⊆ Metric.ball 0 R) :
    ∃ r0 δ : ℝ, 0 ≤ r0 ∧ r0 < R ∧ 0 < δ ∧ ∀ x ∈ K, ‖x‖ ≤ r0 ∧ δ ≤ dist x 0 ∧ δ ≤ dist x 1 := by
  obtain ⟨hc, h0, h1⟩ := hK
  obtain ⟨r0, a1, a2, a3⟩ : ∃ r0 : ℝ, 0 ≤ r0 ∧ r0 < R ∧ ∀ x ∈ K, ‖x‖ ≤ r0 := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, hR, by simp⟩
    · obtain ⟨x0, hx0, hmax⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖x0‖, norm_nonneg _, mem_ball_zero_iff.1 (h hx0), fun x hx => hmax hx⟩
  have key : ∀ a : ℂ, a ∉ K → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ dist x a := fun a ha => by
    obtain ⟨δ, hδ, H⟩ := Metric.isOpen_iff.1 hc.isClosed.isOpen_compl a ha
    exact ⟨δ, hδ, fun x hx => not_lt.1 fun hlt => H (Metric.mem_ball.2 hlt) hx⟩
  obtain ⟨d0, b0, c0⟩ := key 0 h0
  obtain ⟨d1, b1, c1⟩ := key 1 h1
  exact ⟨r0, min d0 d1, a1, a2, lt_min b0 b1, fun x hx =>
    ⟨a3 x hx, (min_le_left _ _).trans (c0 x hx), (min_le_right _ _).trans (c1 x hx)⟩⟩

/-- Small codes around points of the compact are safe. -/
theorem safe_of {K : Set ℂ} {δ : ℝ} (h : ∀ x ∈ K, δ ≤ dist x 0 ∧ δ ≤ dist x 1) {N : ℕ} (hN : 5 * coarse N < δ) (c : GridCode)
    (x : ℂ) (hx : x ∈ K) (hxc : inAncestry wideGeometry x (gridShell wideGeometry c)) (hr : (gridShell wideGeometry c).radius ≤ fine N) :
    safe c := by
  have t1 := ancestry_dist hxc
  have h2 := rad_pos c
  have h3 := hr.trans (fine_le N)
  have key : ∀ a : ℂ, δ ≤ dist x a → a ∉ Metric.closedBall (actualShell c).center (shellGeometry.enlargement * (actualShell c).radius) :=
    fun a ha hm => by
      have h4 : dist a (gridShell wideGeometry c).center ≤ 4 * (gridShell wideGeometry c).radius := hm
      have h5 := dist_triangle_right x a (gridShell wideGeometry c).center
      linarith
  exact ⟨isCompact_closedBall _ _, key 0 (h x hx).1, key 1 (h x hx).2⟩

theorem near_in {k0 : ℕ} {Rl Rw : ℝ} {N : ℕ} (hN : Rl + 60 * coarse N < Rw) (d : GridCode) (hd : Near k0 Rl N d) :
    P348.In shellWindow (P348.Dk Rw) wideGeometry d := by
  refine P348.in_disk wideGeometry_valid (le_refl 2) band ?_
  obtain ⟨-, -, h1, h2⟩ := hd
  have e : wideGeometry.outerCircle = 30 := rfl
  rw [e]; linarith

/-- **The reference estimate**: the constants stand before the profile and the compact. -/
theorem Gap3_of : CriticalFK.P568.Gap3 := by
  intro α hα
  obtain ⟨F₀⟩ := fix0 hα
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : (0 : ℝ) < F₀.q := by exact_mod_cast F₀.hq
  refine ⟨par α F₀.k0 F₀.L F₀.q, ⟨F₀.hk0, ?_, ?_, ?_⟩, F₀.q₀, F₀.hq₀.1, ?_⟩
  · change 0 < (F₀.q : ℝ) * Real.log 2 / 4; positivity
  · change 0 < α / (2 * (F₀.q : ℝ)); positivity
  · change 0 < Real.log 2 / 9; positivity
  intro Ψ hΨ hgood R hR K hK hKR
  obtain ⟨r0, δ, hr0, hr0R, hδ, hroom⟩ := room hK hR hKR
  set Rl : ℝ := (r0 + R) / 2 with hRl
  have hRl1 : r0 < Rl := by linarith
  have hRl2 : Rl < R := by linarith
  have hRl0 : 0 ≤ Rl := by linarith
  obtain ⟨F, e1, e2, e3, e4⟩ := enlarge F₀ hRl0
  rw [← e1, ← e2, ← e3]
  rw [← e4] at hgood
  clear e1 e2 e3 e4 hq
  set Rw : ℝ := min ((Rl + R) / 2) (Rl + 1) with hRw
  have hRw1 : Rl < Rw := lt_min (by linarith) (by linarith)
  have hRw0 : 0 < Rw := by linarith
  have hRw2 : Rw < R := (min_le_left _ _).trans_lt (by linarith)
  have hRwb : Rw < F.Rb := by
    have := min_le_right ((Rl + R) / 2) (Rl + 1); have := F.hRb; have := F.e.hϱ; have := F.mesh.1; linarith
  -- the labels
  have hch : ∀ N : ℕ, ∃ G : Finset ℤ, (∃ G' : Finset ℤ, GoodLabels α N G' ∧ ∀ i ∈ G', referenceFailure Ψ i ≤ ENNReal.ofReal F.q₀) →
      GoodLabels α N G ∧ ∀ i ∈ G, referenceFailure Ψ i ≤ ENNReal.ofReal F.q₀ := fun N => by
    by_cases h : ∃ G' : Finset ℤ, GoodLabels α N G' ∧ ∀ i ∈ G', referenceFailure Ψ i ≤ ENNReal.ofReal F.q₀
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨∅, fun h' => (h h').elim⟩
  choose G hG using hch
  obtain ⟨N₁, href⟩ := F.ref hα wideGeometry_mesh
  obtain ⟨N₂, hcnd⟩ := F.in_all band hRw1
  -- laws
  have hpe := P342.exterior_prob R
  have hps : IsProbabilityMeasure (shellLaw R) := by unfold shellLaw; infer_instance
  have hpd := P53.disk_probability 0 F.hRb0
  have hpo : IsProbabilityMeasure (P348.omLaw F.Rb) := by unfold P348.omLaw; infer_instance
  have mΦ : Measurable fun ω : ShellSample => (gaugePair (P348.Dk Rw) ω.1, ω.2) :=
    ((P342.measurable_gaugePair _).comp measurable_fst).prodMk measurable_snd
  have mΘ : Measurable fun s : P348.Om F.Rb => (P348.readPair (P348.Dk Rw) s.1, s.2) :=
    ((P348.measurable_readPair hRwb.le).comp measurable_fst).prodMk measurable_snd
  set Ch : ℝ≥0∞ := ENNReal.ofReal (8 * F.Cg * Real.exp (F.C1 / 2 - wideGeometry.displacement + F.w / 4)) with hCh
  have hrate : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.exp (-(P348.Fix.yy N / 4))) * (F.Cf + Ch)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => Real.exp (-(P348.Fix.yy N / 4))) atTop (𝓝 0) := by
      refine (P348.tend_exp (a := Real.log 2 / 4) (by positivity)).congr fun N => ?_
      congr 1; unfold P348.Fix.yy; ring
    have h3 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (b := F.Cf + Ch)
      (Or.inr (ENNReal.add_ne_top.2 ⟨F.Cf_fin, ENNReal.ofReal_ne_top⟩))
    simpa using h3
  have small : ∀ (A : ℝ) {η : ℝ}, 0 < η → ∀ᶠ N : ℕ in atTop, A * coarse N < η := fun A η hη => by
    have h1 := coarse_lim.const_mul A
    rw [mul_zero] at h1
    exact h1.eventually (gt_mem_nhds hη)
  refine to_zero mΦ mΘ (P348.gauge_ac hRw0 hRwb hRw2) hrate
    (B := fun N => F.BN (W := P348.Dk Rw) K (ev Ψ) N (G N) ∪ highW (W := P348.Dk Rw) F.k0 Rl (F.w / 4) N) ?_
  filter_upwards [hgood, eventually_ge_atTop N₁, eventually_ge_atTop N₂, small 9 (sub_pos.2 hRl1), small 60 (sub_pos.2 hRw1), small 5 hδ]
    with N hN hN1 hN2 s1 s2 s3
  obtain ⟨g1, g2⟩ := hG N hN
  have hin := near_in (k0 := F.k0) (Rl := Rl) (Rw := Rw) (N := N) (by linarith)
  refine ⟨(F.meas_BN band_nonempty (ev_meas hΨ) K (hcnd N hN2 (G N))).union (highW_measurable _ _ _ _), ?_, ?_⟩
  · rw [preimage_union, mul_add]
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · exact (measure_mono (F.big band_nonempty hRwb.le (hcnd N hN2 (G N)))).trans
        (href N hN1 (ev Ψ) (ev_meas hΨ) (G N) g1 (fun i hi => (failure_eq Ψ i).trans_le (g2 i hi)) K
          fun x hx => (hroom x hx).1.trans hRl1.le)
    · exact (measure_mono (high_sub F hRwb.le hin)).trans (F.high_num N)
  · rw [model_apply R hΨ (bad_measurable _ K N)]
    refine measure_mono fun ω hω => ?_
    by_contra hno
    have hno' := not_or.1 hno
    exact hω (witness F g1 (hcnd N hN2 (G N)) hin (fun x hx => (hroom x hx).1) (by linarith)
      (safe_of (fun x hx => (hroom x hx).2) s3) hno'.1 hno'.2)

end CriticalFK.P1452

