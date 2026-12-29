import CriticalFK.P461Side

/-! P461, part 11: the planar lemma. A short arc from the right of the contact meets the hanging disk at the end of its counterclockwise run. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open QuantumZipper (H Hbar)
open InteractingSLE InteractingSLE.YuanCharacterisation
namespace CriticalFK.P461.Hang
variable {Φ : ℂ → ℂ} (P : Hang Φ)

/-- The mapping-out function of the slit with its real boundary values. -/
def sgb (Φ : ℂ → ℂ) : ℂ → ℂ := extendFrom (out Φ) (sg Φ)

include P

theorem real_slit {x : ℝ} (hx : (x : ℂ) ∈ slit Φ) : x = 0 := by
  obtain ⟨r, hr, he⟩ := of_mem_slit hx
  rcases eq_or_lt_of_le hr.2 with h1 | h1
  · rw [h1, ofReal_one, P.one] at he; exact_mod_cast he.symm
  · have : Φ r ∈ H := P.maps (by rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hr.1])
    rw [he] at this; simp [QuantumZipper.H] at this

theorem ball_out {x : ℂ} (hx : x ∉ slit Φ) : ∃ ρ > 0, ∀ ρ' ≤ ρ, ball x ρ' ∩ out Φ = ball x ρ' ∩ H := by
  obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 P.isCompact_slit.isClosed.isOpen_compl x hx
  refine ⟨ρ, hρ, fun ρ' hle => ?_⟩
  rw [P.out_eq]
  ext z
  exact ⟨fun hz => ⟨hz.1, hz.2.1⟩, fun hz => ⟨hz.1, hz.2, h (ball_subset_ball hle hz.1)⟩⟩

theorem mem_closure_out {z : ℂ} (hz : z ∈ Hbar) (hs : z ∉ slit Φ) : z ∈ closure (out Φ) := by
  obtain ⟨ρ, hρ, h⟩ := P.ball_out hs
  have h1 : z ∈ closure (H : Set ℂ) := by rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]; exact hz
  rw [Metric.mem_closure_iff] at h1 ⊢
  intro ε hε
  obtain ⟨w, hw, hd⟩ := h1 (min ε ρ) (lt_min hε hρ)
  have h2 : w ∈ ball z ρ ∩ H := ⟨by rw [mem_ball, dist_comm]; exact hd.trans_le (min_le_right _ _), hw⟩
  rw [← h ρ le_rfl] at h2
  exact ⟨w, h2.2, hd.trans_le (min_le_left _ _)⟩

theorem real_limit {z : ℂ} (hz : z ∈ Hbar) (hs : z ∉ slit Φ) :
    ∃ y ∈ Hbar, sF Φ y = z ∧ Tendsto (sg Φ) (𝓝[out Φ] z) (𝓝 y) := by
  have : NeBot (𝓝[out Φ] z) := mem_closure_iff_nhdsWithin_neBot.1 (P.mem_closure_out hz hs)
  obtain ⟨ρ0, hρ0, hb⟩ := P.ball_out hs
  refine P.ext.tendsto_of_tendsto (fun U hU => ?_) (by
    filter_upwards [self_mem_nhdsWithin] with w hw using QuantumZipper.H_subset_Hbar (P.ext.gm hw)) ?_
  · obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhdsWithin_iff.1 hU
    refine ⟨ball z (min ρ ρ0) ∩ out Φ, inter_comm (out Φ) _ ▸ inter_mem_nhdsWithin _ (ball_mem_nhds _ (lt_min hρ hρ0)),
      (inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _))).trans hρU, ?_, P.ext.gd.continuousOn.mono inter_subset_right⟩
    rw [hb _ (min_le_right _ _)]
    exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  · refine Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (P.ext.Fg w hw).symm

theorem sgb_cont : ContinuousOn (sgb Φ) (Hbar \ slit Φ) :=
  continuousOn_extendFrom (fun _ hz => P.mem_closure_out hz.1 hz.2) fun z hz => by
    obtain ⟨y, -, -, hy⟩ := P.real_limit hz.1 hz.2
    exact ⟨y, hy⟩

theorem sgb_spec {z : ℂ} (hz : z ∈ Hbar) (hs : z ∉ slit Φ) : sgb Φ z ∈ Hbar ∧ sF Φ (sgb Φ z) = z := by
  obtain ⟨y, h1, h2, hy⟩ := P.real_limit hz hs
  rw [sgb, extendFrom_eq (P.mem_closure_out hz hs) hy]
  exact ⟨h1, h2⟩

theorem sgb_eq {z : ℂ} (hz : z ∈ out Φ) : sgb Φ z = sg Φ z := extendFrom_extends P.ext.gd.continuousOn z hz

theorem sgb_real {x : ℝ} (hx : x ≠ 0) : sgb Φ x = ((sgb Φ x).re : ℂ) := by
  have hs : (x : ℂ) ∉ slit Φ := fun h => hx (P.real_slit h)
  obtain ⟨h1, h2⟩ := P.sgb_spec (z := x) (show (0 : ℝ) ≤ (x : ℂ).im by simp) hs
  have h3 : (sgb Φ x).im = 0 := P.ext.im_eq_zero h1 (by
    show sF Φ (sgb Φ x) ∉ out Φ
    rw [h2, P.out_eq]; exact fun h => by have := h.1; simp [QuantumZipper.H] at this)
  exact Complex.ext (by simp) (by simpa using h3)

/-- The two rays are mapped to the two sides of the image of the tip. -/
theorem ray {W : ℝ} (hW : sF Φ W = Φ (1 / 2 : ℝ)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : ℝ} (hx : 0 < σ * x) :
    0 < σ * ((sgb Φ x).re - W) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨M, hM⟩ := P.ext.bdd
  have hne : ∀ t : ℝ, 0 < t → σ * t ≠ 0 := fun t ht => mul_ne_zero (fun h0 => by simp [h0] at hσ2) ht.ne'
  set c : ℝ → ℝ := fun t => σ * ((sgb Φ ((σ * t : ℝ) : ℂ)).re - W) with hc
  have hsl : ∀ t : ℝ, 0 < t → (((σ * t : ℝ)) : ℂ) ∈ Hbar \ slit Φ := fun t ht =>
    ⟨show (0 : ℝ) ≤ (((σ * t : ℝ)) : ℂ).im by simp, fun h => hne t ht (P.real_slit h)⟩
  have hcc : ContinuousOn c (Ioi 0) := by
    have h1 : ContinuousOn (fun t : ℝ => sgb Φ ((σ * t : ℝ) : ℂ)) (Ioi 0) := P.sgb_cont.comp (by fun_prop) hsl
    exact continuousOn_const.mul ((continuous_re.comp_continuousOn h1).sub continuousOn_const)
  have hc0 : ∀ t : ℝ, 0 < t → c t ≠ 0 := fun t ht h0 => by
    have h1 : (sgb Φ ((σ * t : ℝ) : ℂ)).re = W := by
      rcases mul_eq_zero.1 h0 with h | h
      · simp [h] at hσ2
      · linarith
    have h2 := (P.sgb_spec (hsl t ht).1 (hsl t ht).2).2
    rw [P.sgb_real (hne t ht), h1, hW] at h2
    have h3 : Φ (1 / 2 : ℝ) ∈ H := P.maps (by rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos] <;> norm_num)
    rw [h2] at h3; simp [QuantumZipper.H] at h3
  have hbig : ∀ t : ℝ, 0 < t → t - M - σ * W ≤ c t := fun t ht => by
    obtain ⟨h1, h2⟩ := P.sgb_spec (hsl t ht).1 (hsl t ht).2
    have h3 := hM _ h1
    change ‖sF Φ (sgb Φ ((σ * t : ℝ) : ℂ)) - _‖ ≤ M at h3
    rw [h2] at h3
    have h4 := (Complex.abs_re_le_norm _).trans h3
    rw [sub_re, ofReal_re, abs_le] at h4
    simp only [hc]
    rcases hσ with rfl | rfl <;> linarith [h4.1, h4.2]
  have hx' : x = σ * (σ * x) := by rw [← mul_assoc, hσ2, one_mul]
  have goal : 0 < c (σ * x) := by
    by_contra hneg
    have h1 : c (σ * x) < 0 := lt_of_le_of_ne (not_lt.1 hneg) (hc0 _ hx)
    set X := max (σ * x) (M + σ * W + 1) with hX
    have h2 : 0 < c X := by
      have := hbig X (hx.trans_le (le_max_left _ _))
      have h3 : M + σ * W + 1 ≤ X := le_max_right _ _
      linarith
    have hsub : Icc (σ * x) X ⊆ Ioi 0 := fun t ht => hx.trans_le ht.1
    obtain ⟨t, ht, h0⟩ := isPreconnected_Icc.intermediate_value ⟨le_rfl, le_max_left _ _⟩ ⟨le_max_left _ _, le_rfl⟩
      (hcc.mono hsub) ⟨h1.le, h2.le⟩
    exact hc0 t (hsub ht) h0
  simp only [hc] at goal
  rwa [← hx'] at goal

/-- **The planar lemma.** A connected set near the contact, off the slit, which contains a point of the right ray, contains no point of the left
ray, and it meets the hanging disk only in points near the end of the counterclockwise run which are on the upper side. -/
theorem planar {ε : ℝ} (hε : 0 < ε) : ∃ ρ0 > 0, ∀ N : Set ℂ, IsPreconnected N → N ⊆ Hbar → (∀ r ∈ Icc (1 / 2 : ℝ) 1, Φ r ∉ N) →
    N ⊆ ball 0 ρ0 → (∃ x : ℝ, 0 < x ∧ (x : ℂ) ∈ N) →
    (∀ x : ℝ, x < 0 → (x : ℂ) ∉ N) ∧ ∀ ζ ∈ closedBall (0 : ℂ) 1, Φ ζ ∈ N → 0 < ζ.im ∧ ‖ζ - 1‖ < ε := by
  obtain ⟨W, hW, hWlim⟩ := P.exists_tip
  set p := Φ (1 / 2 : ℝ) with hp
  have hpH : p ∈ H := P.maps (by rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos] <;> norm_num)
  have hp0 : 0 < ‖p‖ := norm_pos_iff.2 fun h0 => by rw [h0] at hpH; simp [QuantumZipper.H] at hpH
  have hWH : (W : ℂ) ∈ Hbar := show (0 : ℝ) ≤ (W : ℂ).im by simp
  -- the distance from the image of the tip
  obtain ⟨c, hc, hcW⟩ : ∃ c > 0, ∀ w ∈ Hbar, ‖sF Φ w‖ ≤ ‖p‖ / 2 → c ≤ dist w W := by
    obtain ⟨c, hc, h⟩ := Metric.continuousWithinAt_iff.1 (P.ext.Fc W hWH) (‖p‖ / 2) (by linarith)
    refine ⟨c, hc, fun w hw hle => not_lt.1 fun hlt => ?_⟩
    have h1 : dist (sF Φ w) (sF Φ W) < ‖p‖ / 2 := h hw hlt
    rw [hW, dist_eq_norm] at h1
    have h2 := norm_sub_norm_le p (sF Φ w)
    rw [norm_sub_rev] at h2
    linarith
  obtain ⟨δ, hδ, hland⟩ := P.ext.land 0 (half_pos hc)
  set δ1 := min δ (‖p‖ / 2) with hδ1
  have hδ1p : 0 < δ1 := lt_min hδ (by linarith)
  have factA : ∀ N : Set ℂ, IsPreconnected N → N ⊆ Hbar \ slit Φ → N ⊆ ball 0 δ1 → ∀ a ∈ N, ∀ b ∈ N, dist (sgb Φ a) (sgb Φ b) ≤ c / 2 :=
    fun N hN hNQ hNb a ha b hb => by
      refine hland (sgb Φ '' N) ?_ (hN.image _ (P.sgb_cont.mono hNQ)) ?_ _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)
      · rintro _ ⟨z, hz, rfl⟩; exact (P.sgb_spec (hNQ hz).1 (hNQ hz).2).1
      · rintro _ ⟨z, hz, rfl⟩
        change dist (sF Φ (sgb Φ z)) 0 < δ
        rw [(P.sgb_spec (hNQ hz).1 (hNQ hz).2).2]
        exact (mem_ball.1 (hNb hz)).trans_le (min_le_left _ _)
  have factC : ∀ N : Set ℂ, IsPreconnected N → N ⊆ Hbar \ slit Φ → N ⊆ ball 0 δ1 → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ x : ℝ, 0 < σ * x → (x : ℂ) ∈ N →
      ∀ a ∈ N, c / 2 ≤ σ * ((sgb Φ a).re - W) := fun N hN hNQ hNb σ hσ x hx hxN a ha => by
    have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hx
    have h1 := P.ray hW hσ hx
    obtain ⟨h2, h3⟩ := P.sgb_spec (hNQ hxN).1 (hNQ hxN).2
    have h4 := hcW _ h2 (by rw [h3]; exact ((mem_ball_zero_iff.1 (hNb hxN)).trans_le (min_le_right _ _)).le)
    rw [P.sgb_real hx0, Complex.dist_of_im_eq (by simp), ofReal_re, ofReal_re, Real.dist_eq] at h4
    have h5 := (Complex.abs_re_le_norm _).trans ((dist_eq_norm (sgb Φ a) (sgb Φ x)).symm.trans_le (factA N hN hNQ hNb a ha x hxN))
    rw [sub_re] at h5
    have h6 := abs_le.1 h5
    rcases hσ with rfl | rfl
    · rw [abs_of_pos (by linarith)] at h4; linarith
    · rw [abs_of_neg (by linarith)] at h4; linarith
  have h1cb : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  obtain ⟨r0, hr0, hr0'⟩ : ∃ r0 ∈ Ioc (0 : ℝ) (1 / 2), ∀ ζ ∈ closedBall (0 : ℂ) 1, ‖ζ - 1‖ < r0 → Φ ζ ∈ ball (0 : ℂ) δ1 := by
    obtain ⟨r, hr, h⟩ := Metric.continuousWithinAt_iff.1 (P.cont 1 h1cb) δ1 hδ1p
    refine ⟨min r (1 / 2), ⟨lt_min hr (by norm_num), min_le_right _ _⟩, fun ζ hζ hlt => ?_⟩
    have := h hζ (by rw [dist_eq_norm]; exact hlt.trans_le (min_le_left _ _))
    rwa [P.one] at this
  have factB : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ ζ ∈ halfDisk σ, ‖ζ - 1‖ < r0 → c / 2 ≤ σ * ((sg Φ (Φ ζ)).re - W) := fun σ hσ ζ hζ hζr => by
    set S := halfDisk σ ∩ ball 1 r0 with hS
    have hSc : IsPreconnected S := ((convex_halfDisk σ).inter (convex_ball _ _)).isPreconnected
    have hScb : S ⊆ closedBall 0 1 := fun z hz => mem_closedBall_zero_iff.2 hz.1.1.le
    set r2 := 1 - r0 / 2 with hr2
    have hr2m : r2 ∈ Ico (1 / 2 : ℝ) 1 := ⟨by linarith [hr0.2, hr0.1], by linarith [hr0.1]⟩
    obtain ⟨x, hx1, hx2, hx3⟩ := P.side hWlim hσ hr2m
    have hr2b : ‖(r2 : ℂ) - 1‖ < r0 := by
      have : (r2 : ℂ) - 1 = ((-(r0 / 2) : ℝ) : ℂ) := by simp only [hr2]; push_cast; ring
      rw [this, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith [hr0.1])]; linarith [hr0.1]
    have hr2cb : (r2 : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hr2m.1, hr2m.2]
    have h4 := hcW x (show (0 : ℝ) ≤ (x : ℂ).im by simp) (by
      rw [hx2]; exact ((mem_ball_zero_iff.1 (hr0' _ hr2cb hr2b)).trans_le (min_le_right _ _)).le)
    rw [Complex.dist_of_im_eq (by simp), ofReal_re, ofReal_re, Real.dist_eq] at h4
    have hne : NeBot (𝓝[halfDisk σ] (r2 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.1
      (mem_closure_halfDisk hσ (by rw [norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hr2m.1, hr2m.2]) (by simp))
    have h5 : dist (sg Φ (Φ ζ)) x ≤ c / 2 := by
      refine le_of_tendsto (tendsto_const_nhds.dist hx3) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_iff_norm.2 hr2b))] with w hw hwb
      have hQ : ∀ z ∈ S, Φ z ∈ out Φ := fun z hz => P.maps_out (halfDisk_sub hz.1)
      have h6 := factA (Φ '' S) (hSc.image _ (P.cont.mono hScb)) (by
          rintro _ ⟨z, hz, rfl⟩
          have h7 := hQ z hz; rw [P.out_eq] at h7
          exact ⟨QuantumZipper.H_subset_Hbar h7.1, h7.2⟩) (by
          rintro _ ⟨z, hz, rfl⟩; exact hr0' z (hScb hz) (mem_ball_iff_norm.1 hz.2)) _
        (mem_image_of_mem _ (⟨hζ, mem_ball_iff_norm.2 hζr⟩ : ζ ∈ S)) _ (mem_image_of_mem _ (⟨hw, hwb⟩ : w ∈ S))
      rwa [P.sgb_eq (hQ _ ⟨hζ, mem_ball_iff_norm.2 hζr⟩), P.sgb_eq (hQ _ ⟨hw, hwb⟩)] at h6
    have h8 := (Complex.abs_re_le_norm _).trans ((dist_eq_norm (sg Φ (Φ ζ)) x).symm.trans_le h5)
    rw [sub_re, ofReal_re] at h8
    have h9 := abs_le.1 h8
    rcases hσ with rfl | rfl
    · rw [abs_of_nonneg (by linarith)] at h4; linarith
    · rw [abs_of_nonpos (by linarith)] at h4; linarith
  -- points of the closed disk with a small image are near `1`
  obtain ⟨ρ1, hρ1, hρ1'⟩ : ∃ ρ1 > 0, ∀ ζ ∈ closedBall (0 : ℂ) 1, ‖Φ ζ‖ < ρ1 → ‖ζ - 1‖ < min ε r0 := by
    set C : Set ℂ := closedBall 0 1 \ ball 1 (min ε r0) with hC
    have hCc : IsCompact C := (isCompact_closedBall (0 : ℂ) 1).diff isOpen_ball
    rcases C.eq_empty_or_nonempty with h0 | hne
    · refine ⟨1, one_pos, fun ζ hζ _ => ?_⟩
      by_contra h
      have : ζ ∈ C := ⟨hζ, fun h' => h (mem_ball_iff_norm.1 h')⟩
      rw [h0] at this; exact this
    · obtain ⟨ζ0, hζ0, hmin⟩ := hCc.exists_isMinOn hne ((P.cont.mono sdiff_subset).norm)
      refine ⟨‖Φ ζ0‖, norm_pos_iff.2 fun h0 => hζ0.2 ?_, fun ζ hζ hlt => ?_⟩
      · rw [P.inj hζ0.1 h1cb (h0.trans P.one.symm)]; exact mem_ball_self (lt_min hε hr0.1)
      · by_contra h
        exact absurd (hmin (show ζ ∈ C from ⟨hζ, fun h' => h (mem_ball_iff_norm.1 h')⟩)) (not_le.2 hlt)
  refine ⟨min δ1 ρ1, lt_min hδ1p hρ1, fun N hN hNH hNs hNb ⟨x, hx, hxN⟩ => ?_⟩
  have hNQ : N ⊆ Hbar \ slit Φ := fun z hz => ⟨hNH hz, fun hs => by
    obtain ⟨r, hr, he⟩ := of_mem_slit hs; exact hNs r hr (he ▸ hz)⟩
  have hNb1 : N ⊆ ball 0 δ1 := hNb.trans (ball_subset_ball (min_le_left _ _))
  have hright := factC N hN hNQ hNb1 1 (Or.inl rfl) x (by linarith) hxN
  refine ⟨fun y hy hyN => ?_, fun ζ hζ hζN => ?_⟩
  · have h1 := factC N hN hNQ hNb1 (-1) (Or.inr rfl) y (by linarith) hyN _ hyN
    have h2 := hright _ hyN
    linarith
  · have h1 := hρ1' ζ hζ ((mem_ball_zero_iff.1 (hNb hζN)).trans_le (min_le_right _ _))
    refine ⟨?_, h1.trans_le (min_le_left _ _)⟩
    have h2 : ‖ζ - 1‖ < r0 := h1.trans_le (min_le_right _ _)
    rcases lt_trichotomy ζ.im 0 with h | h | h
    · exfalso
      have hc1 : Continuous fun t : ℝ => ((1 - t : ℝ) : ℂ) * ζ := by fun_prop
      have ht : Tendsto (fun t : ℝ => ((1 - t : ℝ) : ℂ) * ζ) (𝓝[>] 0) (𝓝 ζ) := by
        have := (hc1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      have hIoo : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
      have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, ((1 - t : ℝ) : ℂ) * ζ ∈ halfDisk (-1) := by
        filter_upwards [hIoo] with t ht
        refine ⟨?_, ?_⟩
        · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [ht.2])]
          have := mem_closedBall_zero_iff.1 hζ
          nlinarith [ht.1, ht.2, norm_nonneg ζ]
        · rw [im_ofReal_mul]; nlinarith [ht.2]
      have hlim : Tendsto (fun t : ℝ => sgb Φ (Φ (((1 - t : ℝ) : ℂ) * ζ))) (𝓝[>] 0) (𝓝 (sgb Φ (Φ ζ))) := by
        refine (P.sgb_cont _ (hNQ hζN)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · refine (P.cont ζ hζ).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ht, ?_⟩)
          filter_upwards [hmem] with t ht using mem_closedBall_zero_iff.2 ht.1.le
        · filter_upwards [hmem] with t ht
          have h7 := P.maps_out (halfDisk_sub ht); rw [P.out_eq] at h7
          exact ⟨QuantumZipper.H_subset_Hbar h7.1, h7.2⟩
      have h3 : c / 2 ≤ -1 * ((sgb Φ (Φ ζ)).re - W) := by
        refine ge_of_tendsto (tendsto_const_nhds.mul (((continuous_re.tendsto _).comp hlim).sub tendsto_const_nhds)) ?_
        filter_upwards [hmem, ht (isOpen_ball.mem_nhds (mem_ball_iff_norm.2 h2))] with t ht1 ht2
        have := factB (-1) (Or.inr rfl) _ ht1 (mem_ball_iff_norm.1 ht2)
        rwa [← P.sgb_eq (P.maps_out (halfDisk_sub ht1))] at this
      have h4 := hright _ hζN
      linarith
    · exfalso
      have h3 : ζ = (ζ.re : ℂ) := Complex.ext (by simp) (by simpa using h)
      have h4 : ‖((ζ.re - 1 : ℝ) : ℂ)‖ < r0 := by push_cast; rw [← h3]; exact h2
      rw [norm_real, Real.norm_eq_abs, abs_lt] at h4
      have h5 := (Complex.abs_re_le_norm ζ).trans (mem_closedBall_zero_iff.1 hζ)
      refine hNs ζ.re ⟨by linarith [h4.1, hr0.2], (abs_le.1 h5).2⟩ (h3 ▸ hζN)
    · exact h

end CriticalFK.P461.Hang
