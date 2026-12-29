import CriticalFK.P1452Fix

/-! P1452: where the selection of P348 covers and no coarse code is aligned, the successful codes near the compact are a witness. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1452
open I01 P568 S15

/-- The constants of the plan. -/
def par (α : ℝ) (k0 L q : ℕ) : Parameters := ⟨k0, L, q * Real.log 2 / 4, α / (2 * q), Real.log 2 / 9⟩

/-- The radius of the finest and of the coarsest relevant codes. -/
abbrev fine (N : ℕ) : ℝ := Real.exp (-(Real.log 2 / 9) * N)
abbrev coarse (N : ℕ) : ℝ := Real.exp (-(Real.log 2 / 9 / 2) * N)

theorem fine_le (N : ℕ) : fine N ≤ coarse N := Real.exp_le_exp.2 (by
  have h : 0 ≤ Real.log 2 * N := mul_nonneg (Real.log_pos (by norm_num)).le (Nat.cast_nonneg N)
  linarith)

/-- The codes which can cast a shadow. -/
def Near (k0 : ℕ) (Rl : ℝ) (N : ℕ) (d : GridCode) : Prop :=
  k0 ∣ d.1 ∧ (N : ℤ) ≤ (gridShell wideGeometry d).label ∧ (gridShell wideGeometry d).radius ≤ coarse N ∧
    ‖(gridShell wideGeometry d).center‖ ≤ Rl

/-- Some code which is too coarse for the selection is aligned. -/
def highW {W : Window} (k0 : ℕ) (Rl H : ℝ) (N : ℕ) : Set (LocalPair W × (GridCode → ℕ → ℝ)) :=
  {p | ∃ d, (Near k0 Rl N d ∧ fine N < (gridShell wideGeometry d).radius) ∧
    Aligned wideGeometry (P348.qW p) H (gridShell wideGeometry d)}

theorem highW_measurable {W : Window} (k0 : ℕ) (Rl H : ℝ) (N : ℕ) : MeasurableSet (highW (W := W) k0 Rl H N) := by
  unfold highW
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun d => (MeasurableSet.const _).inter (P348.measurable_alignedW d)

theorem ci_lat {μ : ℝ} (hμ : 0 < μ) {M : ℕ} (hM : 2 ≤ M) (j : ℕ) (n : ℤ) : P348.ci μ M (μ * P348.rr M j * n) j = n := by
  have h0 := mul_pos hμ (P348.rr_pos hM j)
  unfold P348.ci
  rw [mul_div_cancel_left₀ _ h0.ne', Int.floor_eq_iff]
  constructor <;> linarith

theorem lat_box {μ : ℝ} (hμ : 0 < μ) {M : ℕ} (hM : 2 ≤ M) {j : ℕ} {n : ℤ × ℤ} {R : ℝ} (h : ‖P348.lat μ M j n‖ ≤ R) :
    n ∈ P348.box R μ M j := by
  have h1 := P348.ci_box hμ hM h j
  rwa [P348.lat_re, P348.lat_im, ci_lat hμ hM, ci_lat hμ hM] at h1

theorem ancestry_dist {x : ℂ} {c : GridCode} (h : inAncestry wideGeometry x (gridShell wideGeometry c)) :
    dist x (gridShell wideGeometry c).center ≤ 1 / 100 * (gridShell wideGeometry c).radius := by
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e : wideGeometry.gridMesh = 1 / 100 := rfl
  obtain ⟨h1, h2⟩ := h
  rw [e] at h1 h2
  linarith

theorem rad_pos (c : GridCode) : 0 < (gridShell wideGeometry c).radius := by
  change 0 < ((2 : ℕ) : ℝ) ^ (-(c.1 : ℤ)); positivity

variable {α Rl : ℝ} (F : Fx α Rl)

/-- A coarse aligned code of the big disk is a high reading. -/
theorem high_sub {Rw : ℝ} (hR : Rw ≤ F.Rb) {N : ℕ}
    (hin : ∀ d, Near F.k0 Rl N d → P348.In shellWindow (P348.Dk Rw) wideGeometry d) :
    (fun s : P348.Om F.Rb => (P348.readPair (P348.Dk Rw) s.1, s.2)) ⁻¹' highW F.k0 Rl (F.w / 4) N ⊆
      F.high (fine N) (labelHeight wideGeometry.displacement N - F.w / 4) := by
  rintro s ⟨d, ⟨hd, hr⟩, hal⟩
  have hal' := (P348.aligned_congr (P348.qW_disk hR (hin d hd) s)).1 hal
  obtain ⟨⟨j, hj⟩, hl, -, hc⟩ := hd
  have e : d = P348.cd F.k0 j (d.2.1, d.2.2.1) d.2.2.2 := Prod.ext hj rfl
  rw [e, P348.cd_shell] at hr hal' hc hl
  refine ⟨j, hr, _, lat_box F.mesh.1 F.hM2 (hc.trans (by unfold P348.Fix.R'; linarith [F.mesh.1])), ?_⟩
  have h1 := (abs_le.1 hal'.2).2
  unfold P348.AA
  rw [F.hRo, mul_comm (P348.rr F.M j)]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : labelHeight wideGeometry.displacement N ≤ labelHeight wideGeometry.displacement d.2.2.2 := by
    unfold labelHeight
    have : ((N : ℤ) : ℝ) ≤ (d.2.2.2 : ℝ) := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_right this hlog.le
    linarith
  have h3 : quantumCircle s.1.1 (P348.lat wideGeometry.gridMesh F.M j (d.2.1, d.2.2.1)) (wideGeometry.outerCircle * P348.rr F.M j) +
      2 * Real.log (P348.rr F.M j) + labelHeight wideGeometry.displacement d.2.2.2 ≤ F.w / 4 := h1
  linarith

/-- **The witness.** -/
theorem witness {Ψ : P568.Profile} {K : Set ℂ} {N : ℕ} {G : Finset ℤ} {ω : ShellSample} {Rw r0 : ℝ} (hG : GoodLabels α N G)
    (hcnd : ∀ c ∈ F.cnd N G, P348.In shellWindow (P348.Dk Rw) wideGeometry c)
    (hin : ∀ d, Near F.k0 Rl N d → P348.In shellWindow (P348.Dk Rw) wideGeometry d)
    (hK : ∀ x ∈ K, ‖x‖ ≤ r0) (hr0 : r0 + 9 * coarse N ≤ Rl)
    (hsafe : ∀ c : GridCode, ∀ x ∈ K, inAncestry wideGeometry x (gridShell wideGeometry c) →
      (gridShell wideGeometry c).radius ≤ fine N → safe c)
    (hB : (gaugePair (P348.Dk Rw) ω.1, ω.2) ∉ F.BN (W := P348.Dk Rw) K (ev Ψ) N G)
    (hH : (gaugePair (P348.Dk Rw) ω.1, ω.2) ∉ highW (W := P348.Dk Rw) F.k0 Rl (F.w / 4) N) :
    covered (par α F.k0 F.L F.q) K N (coinRecord Ψ ((gaugeField ω.1, ω.1.2), fun c => ω.2 c 0)) := by
  have hcov := (F.gauge band_nonempty hcnd ω).2 hB
  set S := F.SW (W := P348.Dk Rw) (ev Ψ) N G (gaugePair (P348.Dk Rw) ω.1, ω.2) with hS
  obtain ⟨h1, h2, -⟩ := hcov
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨S.filter fun c => ∃ x ∈ K, inAncestry wideGeometry x (gridShell wideGeometry c), fun c hc => ?_, fun z hz => ?_⟩
  · obtain ⟨hcS, x, hx, hxc⟩ := Finset.mem_filter.1 hc
    obtain ⟨a1, a2, a3, a4, a5⟩ := h1 c hcS
    obtain ⟨b1, -, -, b4⟩ := Finset.mem_filter.1 hcS
    obtain ⟨jc, hjc, nc, -, ic, -, hcd, -, -⟩ := P348.mem_cand.1 b1
    obtain ⟨g1, g2⟩ := hG.1 _ a1
    have hs := hsafe c x hx hxc a3
    have hc1 : c.1 = F.k0 * jc := by rw [hcd]; rfl
    refine ⟨⟨g1, g2, a2, a3, hs⟩, ⟨⟨⟨jc, hc1⟩, le_trans (Int.natCast_nonneg N) g1, a3.trans ?_⟩, a4, ?_⟩,
      decide_eq_true ⟨hs, (success_iff Ψ ω c).1 a5⟩⟩
    · refine Real.exp_le_exp.2 ?_
      change _ ≤ -(Real.log 2 / 9 / 2) * (((gridShell wideGeometry c).label : ℤ) : ℝ)
      have : (((gridShell wideGeometry c).label : ℤ) : ℝ) ≤ 2 * N := by exact_mod_cast g2
      have := mul_le_mul_of_nonneg_left this hlog.le
      linarith
    · rintro d ⟨⟨jd, hjd⟩, -, d3⟩ hlab hlev ⟨y, hy1, hy2⟩ hal
      change d.1 = F.k0 * jd at hjd
      have hlab' : (gridShell wideGeometry d).label = (gridShell wideGeometry c).label := hlab
      have hr : (gridShell wideGeometry d).radius ≤ coarse N := by
        refine d3.trans (Real.exp_le_exp.2 ?_)
        change -(Real.log 2 / 9 / 2) * (((gridShell wideGeometry d).label : ℤ) : ℝ) ≤ _
        rw [hlab']
        have : (N : ℝ) ≤ (((gridShell wideGeometry c).label : ℤ) : ℝ) := by exact_mod_cast g1
        have := mul_le_mul_of_nonneg_left this hlog.le
        linarith
      have hrc : (gridShell wideGeometry c).radius ≤ coarse N := a3.trans (fine_le N)
      have y1 : dist y (gridShell wideGeometry d).center < 4 * (gridShell wideGeometry d).radius := hy1
      have y2 : dist y (gridShell wideGeometry c).center < 4 * (gridShell wideGeometry c).radius := hy2
      have hctr : ‖(gridShell wideGeometry d).center‖ ≤ Rl := by
        have t1 := ancestry_dist hxc
        have t2 := dist_triangle4 (gridShell wideGeometry d).center y (gridShell wideGeometry c).center x
        have t3 := dist_triangle (gridShell wideGeometry d).center x 0
        rw [dist_comm (gridShell wideGeometry d).center y, dist_comm (gridShell wideGeometry c).center x] at t2
        rw [dist_zero_right, dist_zero_right] at t3
        have := hK x hx
        have := rad_pos c
        linarith
      have hN : Near F.k0 Rl N d := ⟨⟨jd, hjd⟩, by rw [hlab']; exact g1, hr, hctr⟩
      have hal' := (P348.aligned_congr (P348.qW_gauge (hin d hN) ω)).2 hal
      by_cases hf : (gridShell wideGeometry d).radius ≤ fine N
      · have e : d = P348.cd F.k0 jd (d.2.1, d.2.2.1) d.2.2.2 := Prod.ext hjd rfl
        have hlt : F.k0 * jd + F.k0 * F.L < F.k0 * jc := by rw [← hjd, ← hc1]; exact hlev
        have hjj : jd < jc := Nat.lt_of_mul_lt_mul_left ((Nat.le_add_right _ _).trans_lt hlt)
        have hd : d ∈ F.cnd N G := by
          refine P348.mem_cand.2 ⟨jd, by omega, (d.2.1, d.2.2.1), ?_, d.2.2.2, ?_, e, ?_, ?_⟩
          · rw [e, P348.cd_shell] at hctr
            exact lat_box F.mesh.1 F.hM2 (hctr.trans (by unfold P348.Fix.R'; linarith [F.mesh.1]))
          · have : (gridShell wideGeometry d).label ∈ G := by rw [hlab']; exact a1
            exact this
          · rw [e, P348.cd_shell] at hf; exact hf
          · rw [e, P348.cd_shell] at hctr
            exact hctr.trans (le_add_of_nonneg_right (mul_nonneg F.mesh.1.le (P348.rr_pos F.hM2 jd).le))
        refine b4 d hd hlab' hlev hal' ⟨y, ?_, ?_⟩
        · have := rad_pos d
          change dist y (gridShell wideGeometry d).center < 5 * (gridShell wideGeometry d).radius
          linarith
        · have := rad_pos c
          change dist y (gridShell wideGeometry c).center < 5 * (gridShell wideGeometry c).radius
          linarith
      · exact hH ⟨d, ⟨hN, not_le.1 hf⟩, hal'⟩
  · refine (h2 z hz).trans (Nat.cast_le.2 (Finset.card_le_card fun c hc => ?_))
    obtain ⟨c1, c2, c3⟩ := Finset.mem_filter.1 hc
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨c1, z, hz, c2⟩, ?_⟩
    have hz' : dist z (gridShell wideGeometry c).center < (3 / 4 - 1 / 4) * (gridShell wideGeometry c).radius := c3
    have := rad_pos c
    change dist z (gridShell wideGeometry c).center < (1 - 1 / 4) * (gridShell wideGeometry c).radius
    linarith

end CriticalFK.P1452
