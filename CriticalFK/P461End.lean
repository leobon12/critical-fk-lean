import CriticalFK.P461Old

/-! P461, part 17: the end of a loop. Here the direction of the loops is used (`hdir`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal
open QuantumZipper (H Hbar)
namespace CriticalFK.P461
open S05 S44

/-- The arc from the point `r` counterclockwise to the angle `t`. -/
def arc (r t : ℝ) : Set ℂ := (fun θ : ℝ => (r : ℂ) * exp (θ * I)) '' Icc 0 t

theorem norm_arc {r t : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ arc r t) : ‖z‖ = r := by
  obtain ⟨θ, -, rfl⟩ := hz
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hr]

theorem arc_Hbar {r t : ℝ} (hr : 0 < r) (ht : t ≤ Real.pi) : arc r t ⊆ Hbar := by
  rintro _ ⟨θ, hθ, rfl⟩
  show 0 ≤ ((r : ℂ) * exp (θ * I)).im
  rw [im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  exact mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans ht))

theorem arc_conn (r t : ℝ) : IsPreconnected (arc r t) := isPreconnected_Icc.image _ (by fun_prop)

theorem mem_arc_zero {r t : ℝ} (ht : 0 ≤ t) : (r : ℂ) ∈ arc r t := ⟨0, ⟨le_rfl, ht⟩, by simp⟩

namespace Good
variable {h : IGBlueprint.HField} (G : Good h) {A : Set ℂ} {Q : ℂ → ℂ} {u : ℝ → ℝ≥0} {τ : ℝ} (C : Chrt h A Q u τ)
include G C

/-- The small radius: the bounds which the end of the loop needs. -/
theorem exists_radius {n : ℕ} {x0 : ℝ} (hx0 : 0 < τ * x0) (hux : u x0 = contact h n) {δ ε η : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hη : 0 < η) : ∃ r > 0, r < η ∧ (∀ w ∈ Hbar, dist w x0 = r → dist (Q w) (trunkAt h (contact h n)) < δ) ∧ ∃ v : ℝ≥0, contact h n < v ∧
      (sA h v : ℝ) < tE h n + ε ∧ Q ((τ * r + x0 : ℝ) : ℂ) = trunkAt h v ∧ (trunkAt h v).im ≠ 0 ∧ ∀ m, Met h m → trunkAt h v ∉ ring h m := by
  have hτ2 := sq_sgn C.sgn
  have hz0 : Q x0 = trunkAt h (contact h n) := by rw [C.ray x0 hx0, hux]
  obtain ⟨η1, hη1, hQ⟩ := Metric.continuousWithinAt_iff.1 (C.cont x0 (show (0 : ℝ) ≤ (x0 : ℂ).im by simp)) δ hδ
  obtain ⟨b, hb, hbt⟩ : ∃ b > contact h n, ∀ v ∈ Ioo (contact h n) b, slowAfter h v < slowAfter h (contact h n) + ε := by
    have h1 := (tendsto_right (h := h) (contact h n)).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
    obtain ⟨b, hb, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one (contact h n))).1 h1
    exact ⟨b, hb, fun v hv => h2 hv⟩
  set η2 := min η η1 / 2 with hη2
  have hη2p : 0 < η2 := half_pos (lt_min hη hη1)
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 < τ * (τ * t + x0) := fun t ht => by rw [mul_add, ← mul_assoc, hτ2]; linarith
  have hu1 : contact h n < u (τ * η2 + x0) := hux ▸ C.mono _ _ hx0 (hpos _ hη2p.le) (by rw [mul_add, ← mul_assoc, hτ2]; linarith)
  obtain ⟨v, hv, hvim, hvr⟩ := G.dense_trunk (lt_min hb hu1)
  have huc : ContinuousOn (fun t : ℝ => u (τ * t + x0)) (Icc 0 η2) := C.ucont.comp (by fun_prop) fun t ht => hpos t ht.1
  obtain ⟨r, hr, hrv⟩ := intermediate_value_Icc hη2p.le huc (show v ∈ Icc _ _ from
    ⟨by simp only [mul_zero, zero_add]; exact hux ▸ hv.1.le, (hv.2.trans_le (min_le_right _ _)).le⟩)
  have hrv : u (τ * r + x0) = v := hrv
  have hr0 : 0 < r := lt_of_le_of_ne hr.1 fun h0 => by
    rw [← h0, mul_zero, zero_add, hux] at hrv; exact hv.1.ne hrv
  have hrη : r < min η η1 := by have := hr.2; linarith
  refine ⟨r, hr0, hrη.trans_le (min_le_left _ _), fun w hw hd => ?_, v, hv.1, hbt v ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩, ?_, hvim, hvr⟩
  · rw [← hz0]; exact hQ hw (hd ▸ hrη.trans_le (min_le_right _ _))
  · rw [C.ray _ (hpos r hr0.le), hrv]

/-- **The end of a loop.** The loop `n` lies in the piece with the chart `Q` and is run in the direction `-τ`. -/
theorem loop_end {n : ℕ} (hn : Met h n) (hA : filling h n ⊆ A) (hdir : (turn h n : ℝ) = -τ) {s : ℝ≥0} (hs : s ∈ Ioo (tS h n) (tE h n))
    {ε : ℝ} (hε : 0 < ε) : ∃ N : Set ℂ, IsPreconnected N ∧ N ⊆ ball (slow h (tE h n)) ε ∧ N ⊆ H ∧ Disjoint N (pas h s) ∧
      (∃ v, tE h n < v ∧ dist v (tE h n) < ε ∧ slow h v ∈ N) ∧ ∃ v, s < v ∧ v < tE h n ∧ dist v (tE h n) < ε ∧ slow h v ∈ N := by
  obtain ⟨ψ, x0, hψH, hψ, hx0, hux, P⟩ := G.base C hn hA
  have hτ := C.sgn
  have ha := G.startPt_norm hn
  set Φ := hung τ x0 ψ (startPt h n) with hΦ
  have hz0e : slow h (tE h n) = trunkAt h (contact h n) := G.slow_tE hn
  have hz0r : trunkAt h (contact h n) ∈ ring h n := G.contact_mem hn
  rw [hz0e]
  set z0 := trunkAt h (contact h n) with hz0
  have hz0H : z0 ∈ H := G.ring_H hn hz0r
  have hlen := pauseLen_pos n
  have hse : 0 < (tE h n : ℝ) - s := sub_pos.2 (NNReal.coe_lt_coe.2 hs.2)
  set ε1 := min ε (tE h n - s) / pauseLen n with hε1
  have hε1p : 0 < ε1 := div_pos (lt_min hε hse) hlen
  -- points of the circle near `1` have a small angle
  obtain ⟨εp, hεp, harg⟩ : ∃ εp > 0, ∀ ζ : ℂ, ‖ζ - 1‖ < εp → |arg ζ| < 2 * Real.pi * ε1 := by
    have h1 : ContinuousAt arg 1 := Complex.continuousAt_arg (by simp)
    obtain ⟨εp, hεp, h2⟩ := Metric.continuousAt_iff.1 h1 (2 * Real.pi * ε1) (by positivity)
    exact ⟨εp, hεp, fun ζ hζ => by have := h2 (x := ζ) (by rwa [dist_eq_norm]); rwa [Complex.arg_one, Real.dist_eq, sub_zero] at this⟩
  obtain ⟨ρ0, hρ0, hpl⟩ := P.planar hεp
  obtain ⟨δ3, hδ3, hland⟩ := C.land hz0H (half_pos hρ0)
  set E := G.fin (‖z0‖ + δ3) (δ3 / 2) (half_pos hδ3) with hE
  -- the large earlier loops are far from the contact
  obtain ⟨δ4, hδ4, hfar⟩ : ∃ δ4 > 0, ∀ m ∈ E.toFinset, m ≠ n → ∀ w ∈ ring h m, δ4 ≤ dist w z0 := by
    have h1 : IsClosed (⋃ m ∈ (E.toFinset.filter fun m => m ≠ n), ring h m) := isClosed_biUnion_finset fun m _ => isClosed_frontier
    have h2 : z0 ∉ ⋃ m ∈ (E.toFinset.filter fun m => m ≠ n), ring h m := fun hmem => by
      simp only [mem_iUnion, Finset.mem_filter] at hmem
      obtain ⟨m, ⟨hm, hmn⟩, hmz⟩ := hmem
      exact hmn (G.ring_eq (E.mem_toFinset.1 hm).1 hn hmz hz0r)
    obtain ⟨δ4, hδ4, h3⟩ := Metric.isOpen_iff.1 h1.isOpen_compl z0 h2
    refine ⟨δ4, hδ4, fun m hm hmn w hw => not_lt.1 fun hlt => h3 hlt ?_⟩
    simp only [mem_iUnion, Finset.mem_filter]
    exact ⟨m, ⟨hm, hmn⟩, hw⟩
  have hΦ0 : 0 < ‖Φ 0‖ := norm_pos_iff.2 fun h0 => by
    have := P.maps (mem_ball_self one_pos); rw [h0] at this; simp [QuantumZipper.H] at this
  set δs := min (min ε δ4) (δ3 / 2) with hδs
  have hδsp : 0 < δs := lt_min (lt_min hε hδ4) (half_pos hδ3)
  obtain ⟨r, hr, hrη, hrQ, v', hv', hv't, hrv, hvim, hvr⟩ := G.exists_radius C hx0 hux hδsp hε (lt_min (half_pos hρ0) hΦ0)
  have hbr : Q (bk τ x0 r) = trunkAt h v' := by rw [bk_real, hrv]
  have hvH : trunkAt h v' ∈ H := lt_of_le_of_ne (G.im v') (Ne.symm hvim)
  have hrn : (r : ℂ) ∉ Φ '' closedBall 0 1 := by
    rintro ⟨ζ, hζ, he⟩
    have hp := param_mem hτ ha hζ
    have h1 : ψ (startPt h n * cj τ ζ) = bk τ x0 r := by rw [← he, hΦ, hung, bk_fw hτ]
    have h2 : trunkAt h v' ∈ closure (filling h n) := by
      rw [← hbr, ← h1, hψ _ hp, (G.jor n hn).closure_eq]; exact mem_image_of_mem _ hp
    refine hvr n hn ⟨h2, ?_⟩
    rw [(G.jor n hn).isOpen.interior_eq]; exact G.off n hn v'
  obtain ⟨t, ht, ζ, hζ1, hζt, hfirst⟩ := P.first_hit hr (hrη.trans_le (min_le_right _ _)).le hrn
  have hζcb : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ1.le
  set N0 := arc r t with hN0
  have hζN : Φ ζ ∈ N0 := ⟨t, ⟨ht.1.le, le_rfl⟩, hζt.symm⟩
  have honly : ∀ ξ ∈ closedBall (0 : ℂ) 1, Φ ξ ∈ N0 → ξ = ζ := fun ξ hξ hmem => by
    obtain ⟨θ, hθ, he⟩ := hmem
    rcases eq_or_lt_of_le hθ.2 with h1 | h1
    · subst h1; exact P.inj hξ hζcb (he.symm.trans hζt.symm)
    · have he' : (r : ℂ) * exp (θ * I) = Φ ξ := he
      exact absurd (he' ▸ mem_image_of_mem Φ hξ) (hfirst θ ⟨hθ.1, h1⟩)
  have hNH : N0 ⊆ Hbar := arc_Hbar hr ht.2
  have hNs : ∀ r' ∈ Icc (1 / 2 : ℝ) 1, Φ r' ∉ N0 := fun r' hr' hmem => by
    have h1 := honly r' (by rw [mem_closedBall_zero_iff, norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hr'.1, hr'.2]) hmem
    rw [← h1, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hr'.1])] at hζ1
    have h2 := norm_arc hr hmem
    rw [hζ1, ofReal_one, P.one, norm_zero] at h2
    exact hr.ne h2
  have hNb : N0 ⊆ ball 0 (ρ0 / 2) := fun z hz => mem_ball_zero_iff.2 (norm_arc hr hz ▸ hrη.trans_le (min_le_left _ _))
  have hNx : ∃ x : ℝ, 0 < x ∧ (x : ℂ) ∈ N0 := ⟨r, hr, mem_arc_zero ht.1.le⟩
  obtain ⟨hneg, hup⟩ := hpl N0 (arc_conn r t) hNH hNs (hNb.trans (ball_subset_ball (by linarith))) hNx
  obtain ⟨hζim, hζnear⟩ := hup ζ hζcb hζN
  have hcases : ∀ z ∈ N0, z = r ∨ z ∈ H := fun z hz => by
    rcases eq_or_lt_of_le (show 0 ≤ z.im from hNH hz) with h1 | h1
    · left
      have h2 : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h1.symm)
      have h3 := norm_arc hr hz
      rw [h2, norm_real, Real.norm_eq_abs] at h3
      have h4 : 0 ≤ z.re := not_lt.1 fun h5 => hneg z.re h5 (h2 ▸ hz)
      rw [h2, ← h3, abs_of_nonneg h4]
    · exact Or.inr h1
  have hdist : ∀ z ∈ N0, dist (Q (bk τ x0 z)) z0 < δs := fun z hz => hrQ (bk τ x0 z) (show 0 ≤ z.im from hNH hz) (by rw [dist_bk hτ, norm_arc hr hz])
  -- the time on the loop just before the end
  have hargp : 0 < arg ζ := by
    have h1 : 0 ≤ arg ζ := Complex.arg_nonneg_iff.2 hζim.le
    exact lt_of_le_of_ne h1 fun h2 => hζim.ne' (Complex.arg_eq_zero_iff.1 h2.symm).2
  have hpi := Real.pi_pos
  set q := 1 - arg ζ / (2 * Real.pi) with hq
  have hq1 : q < 1 := by have : 0 < arg ζ / (2 * Real.pi) := by positivity
                         linarith
  have hq2 : 1 - ε1 < q := by
    have h1 := (le_abs_self _).trans_lt (harg ζ hζnear)
    have h2 : arg ζ / (2 * Real.pi) < ε1 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hq0 : 0 ≤ q := by
    have h1 := Complex.arg_le_pi ζ
    have h2 : arg ζ / (2 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hε1l : ε1 * pauseLen n = min ε (tE h n - s) := div_mul_cancel₀ _ hlen.ne'
  set v2 : ℝ≥0 := ⟨tS h n + q * pauseLen n, add_nonneg (tS h n).2 (mul_nonneg hq0 hlen.le)⟩ with hv2
  have hv2c : (v2 : ℝ) = tS h n + q * pauseLen n := rfl
  have hEc := tE_eq G.sep hn
  have hv2e : (tE h n : ℝ) - v2 = (1 - q) * pauseLen n := by rw [hEc, hv2c]; ring
  have hv2s : (tE h n : ℝ) - v2 < min ε (tE h n - s) := by
    rw [hv2e, ← hε1l]; exact mul_lt_mul_of_pos_right (by linarith) hlen
  have hv2lt : v2 < tE h n := NNReal.coe_lt_coe.1 (by have := mul_pos (sub_pos.2 hq1) hlen; linarith)
  have hsv2 : s < v2 := NNReal.coe_lt_coe.1 (by linarith [hv2s.trans_le (min_le_right _ _)])
  have hv2slow : slow h v2 = Q (bk τ x0 (Φ ζ)) := by
    have hp := param_mem hτ ha hζcb
    rw [slow_tour G.sep hn ⟨(hs.1.trans hsv2).le, hv2lt.le⟩, hv2c, add_sub_cancel_left, mul_div_cancel_right₀ _ hlen.ne', loopRun_eq, hdir, hq,
      ← circle_end hτ _ hζ1, hΦ, hung, bk_fw hτ, hψ _ hp]
  refine ⟨(fun z => Q (bk τ x0 z)) '' N0, (arc_conn r t).image _ (C.cont.comp continuous_bk.continuousOn hNH), ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hdist z hz).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  · rintro _ ⟨z, hz, rfl⟩
    rcases hcases z hz with rfl | h1
    · show Q (bk τ x0 r) ∈ H
      rw [hbr]; exact hvH
    · exact C.subH (C.img ▸ mem_image_of_mem Q (show bk τ x0 z ∈ H from h1))
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hp
    have hp : Q (bk τ x0 z) ∈ pas h s := hp
    obtain ⟨r', hr', he⟩ := mem_pas.1 hp
    rcases hcases z hz with rfl | h1
    · have h2 : tE h n < sB h v' := sA_lt_sB hv'
      have h3 : slow h (sB h v') = trunkAt h v' := G.slow_sB v'
      obtain ⟨-, m, hm, -, h4, -⟩ := G.new_point (fut_of_tour hs) h2 hr' (by rw [he, hbr, h3])
      rw [h3] at h4; exact hvr m hm h4
    · have hbH : bk τ x0 z ∈ H := h1
      have hwA : Q (bk τ x0 z) ∈ A := C.img ▸ mem_image_of_mem Q hbH
      rcases slow_cases (h := h) r' with h2 | ⟨m, hm, h2⟩
      · rw [← he, h2] at hwA; exact C.free _ hwA
      · have hwm : Q (bk τ x0 z) ∈ ring h m := he ▸ G.slow_mem_ring hm h2
        by_cases hmn : m = n
        · subst hmn
          have h3 := hwm
          unfold ring at h3; rw [(G.jor m hm).frontier_eq] at h3
          obtain ⟨ζ', hζ', he'⟩ := h3
          have hζ'cb := sphere_subset_closedBall hζ'
          have h4 : Q (ψ ζ') = Q (bk τ x0 z) := (hψ ζ' hζ'cb).trans he'
          have h5 : ψ ζ' = bk τ x0 z := C.inj (C.mem_H (hψH hζ'cb) (h4 ▸ hwA)) hbH h4
          obtain ⟨ξ, hξ, hξe⟩ := exists_param hτ ha hζ'cb
          have h6 : Φ ξ = z := by rw [hΦ, hung, hξe, h5, fw_bk hτ]
          have h7 := honly ξ hξ (h6 ▸ hz)
          rw [← h6, h7, ← hv2slow] at hp
          exact G.loop_not_pas hn hs ⟨hsv2, hv2lt⟩ hp
        · have hlt : contact h m < contact h n := by
            refine lt_of_le_of_ne ?_ fun h3 => hmn (G.sep _ _ hm hn h3)
            rw [← h2, ← slowTrunk_tour (Ioo_subset_Icc_self hs)]; exact slowTrunk_mono hr'
          have hd := hdist z hz
          have hmE : m ∉ E.toFinset := fun hmE =>
            not_lt.2 (hfar m hmE hmn _ hwm) (hd.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
          have hd3 : dist (Q (bk τ x0 z)) z0 < δ3 / 2 := hd.trans_le (min_le_right _ _)
          have hdm : diam (closure (filling h m)) ≤ δ3 / 2 := by
            by_contra h3
            refine hmE (E.mem_toFinset.2 ⟨hm, ⟨_, ring_sub hwm, ?_⟩, not_le.1 h3⟩)
            rw [mem_closedBall_zero_iff]
            rw [dist_eq_norm] at hd3
            linarith [norm_sub_norm_le (Q (bk τ x0 z)) z0]
          refine G.off_old C hn hm hlt hψ hx0 hux (fun N a b c d e => (hpl N a b c d e).1) hland (arc_conn r t) hNH hNb hNs hNx hz h1 hwm
            fun w hw => ?_
          have h5 := dist_le_diam_of_mem (G.isBounded_ring hm) hw (ring_sub hwm)
          linarith [dist_triangle w (Q (bk τ x0 z)) z0]
  · refine ⟨sB h v', sA_lt_sB hv', ?_, ⟨r, mem_arc_zero ht.1.le, ?_⟩⟩
    · have h1 : (tE h n : ℝ) < sB h v' := NNReal.coe_lt_coe.2 (sA_lt_sB hv')
      have h2 : (sB h v' : ℝ) ≤ sA h v' := NNReal.coe_le_coe.2 (sB_le_sA v')
      rw [NNReal.dist_eq, abs_of_pos (by linarith)]; linarith
    · show Q (bk τ x0 r) = _
      rw [hbr, G.slow_sB]
  · refine ⟨v2, hsv2, hv2lt, ?_, ⟨Φ ζ, hζN, hv2slow.symm⟩⟩
    have h1 : (v2 : ℝ) < tE h n := NNReal.coe_lt_coe.2 hv2lt
    rw [NNReal.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
    exact hv2s.trans_le (min_le_left _ _)

end Good
end CriticalFK.P461
