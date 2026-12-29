import CriticalFK.P1369Radial
import CriticalFK.P205Mean

/-! P1369: the geometric composition. The cutoff is chosen as a function `H` of the log-depth alone:
one below `d`, zero above `2 d`, where `3 d` is the log-depth of a collar inside the other side. So
`θ n = (G n · H) ∘ depth` has a compact support in the annulus, and its Laplacian has no mixed
terms, since `G n = 1` where `H` is not one. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ContDiff Laplacian
namespace CriticalFK.P1369
open S10 P801 P205 P1180 P1246 P1319

variable {f : SphereMap} {V : Region}

theorem exp_lt {x : ℝ} (h : x < 0) : Real.exp x < 1 :=
  (Real.exp_lt_exp.2 h).trans_eq Real.exp_zero

/-- The compact band of log-depths in `[α, β]`. -/
def band (f : SphereMap) (α β : ℝ) : Set ℂ :=
  localCoord f '' {w : ℂ | Real.exp (-β) ≤ ‖w‖ ∧ ‖w‖ ≤ Real.exp (-α)}

theorem band_compact (hf : Extended f disc V) {α β : ℝ}
    (hin : ∀ w : ℂ, Real.exp (-β) ≤ ‖w‖ → ‖w‖ ≤ Real.exp (-α) → w ∈ finDisc f) :
    IsCompact (band f α β) := by
  refine IsCompact.image_of_continuousOn ?_ fun w hw =>
    (local_cont hf (hin w hw.1 hw.2)).continuousWithinAt
  refine (isCompact_closedBall (0 : ℂ) (Real.exp (-α))).of_isClosed_subset ?_ fun w hw =>
    mem_closedBall_zero_iff.2 hw.2
  exact (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

theorem mem_band (hf : Extended f disc V) {α β : ℝ} (hα : 0 < α) {z : ℂ} (hz : z ∈ flat V)
    (h : dep (coord f) z ∈ Icc α β) : z ∈ band f α β := by
  have h0 : 0 < ‖coord f z‖ := by
    refine (norm_nonneg _).lt_of_ne fun h' => ?_
    have := h.1
    rw [dep, ← h', Real.log_zero] at this
    linarith
  refine ⟨coord f z, ⟨?_, ?_⟩, local_coord hf hz⟩
  · rw [← Real.le_log_iff_exp_le h0]
    have := h.2
    unfold dep at this
    linarith
  · rw [← Real.log_le_iff_le_exp h0]
    have := h.1
    unfold dep at this
    linarith

theorem band_coord (hf : Extended f disc V) {α β : ℝ}
    (hin : ∀ w : ℂ, Real.exp (-β) ≤ ‖w‖ → ‖w‖ ≤ Real.exp (-α) → w ∈ finDisc f) {z : ℂ}
    (hz : z ∈ band f α β) : z ∈ flat V ∧ coord f z ≠ 0 := by
  obtain ⟨w, hw, rfl⟩ := hz
  have h1 := hin w hw.1 hw.2
  refine ⟨local_mem hf h1, ?_⟩
  rw [coord_local hf h1]
  exact norm_pos_iff.1 ((Real.exp_pos _).trans_le hw.1)

theorem off_support {b : ℝ → ℝ} {α β x : ℝ} (hb : tsupport b ⊆ Icc α β) (hx : x ∉ Icc α β) :
    b x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hb h)

theorem tsupport_dd {F : ℝ → ℝ} {α β : ℝ} (hF : tsupport F ⊆ Icc α β) :
    tsupport (deriv (deriv F)) ⊆ Icc α β :=
  ((tsupport_deriv_subset (𝕜 := ℝ)).trans (tsupport_deriv_subset (𝕜 := ℝ))).trans hF

/-- A source is a test in the annulus. -/
theorem exists_src (hf : Extended f disc V) {A : Set ℂ} {α β : ℝ} (hα : 0 < α)
    (hin : ∀ w : ℂ, Real.exp (-β) ≤ ‖w‖ → ‖w‖ ≤ Real.exp (-α) → w ∈ finDisc f ∧ localCoord f w ∈ A)
    {b : ℝ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hs : tsupport b ⊆ Icc α β) :
    ∃ φ : PlaneTest, (∀ z, φ z = src (flat V) (coord f) b z) ∧ tsupport φ ⊆ A := by
  have hin' := fun w h1 h2 => (hin w h1 h2).1
  have hO := flat_open hf.1.2.1.1
  obtain ⟨h1, h2, h3⟩ := smooth_of_compact (g := src (flat V) (coord f) b)
    (band_compact hf hin') (fun z hz => by
      by_cases hV : z ∈ flat V
      · simp [src, off_support hs fun h => hz (mem_band hf hα hV h)]
      · simp [src, hV])
    fun z hz => src_smooth hO (coord_diff hf) hb (band_coord hf hin' hz).1 (band_coord hf hin' hz).2
  refine ⟨⟨_, h1, h2, subset_univ _⟩, fun z => rfl, h3.trans ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (hin w hw.1 hw.2).2

/-- A compact profile gives a Dirichlet test in the annulus with a known Laplacian. -/
theorem exists_rad (hf : Extended f disc V) {A : Set ℂ} {α β : ℝ} (hα : 0 < α)
    (hin : ∀ w : ℂ, Real.exp (-β) ≤ ‖w‖ → ‖w‖ ≤ Real.exp (-α) → w ∈ finDisc f ∧ localCoord f w ∈ A)
    {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : tsupport F ⊆ Icc α β) :
    ∃ θ : LQGMetric.MarkovZB.zsSub A, (∀ z, θ.1 z = rad (flat V) (coord f) F z) ∧
      ∀ z, lap θ z = -src (flat V) (coord f) (deriv (deriv F)) z := by
  have hin' := fun w h1 h2 => (hin w h1 h2).1
  have hO := flat_open hf.1.2.1.1
  have h0 : ∀ z ∉ band f α β, rad (flat V) (coord f) F z = 0 := fun z hz => by
    by_cases hV : z ∈ flat V
    · simp [rad, off_support hs fun h => hz (mem_band hf hα hV h)]
    · simp [rad, hV]
  obtain ⟨h1, h2, h3⟩ := smooth_of_compact (band_compact hf hin') h0
    fun z hz => rad_smooth hO (coord_diff hf) hF (band_coord hf hin' hz).1 (band_coord hf hin' hz).2
  have h4 : band f α β ⊆ A := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hin w hw.1 hw.2).2
  refine ⟨⟨_, h1, h2, h3.trans h4⟩, fun z => rfl, fun z => ?_⟩
  show -(2 * Real.pi)⁻¹ * Δ (rad (flat V) (coord f) F) z = _
  by_cases hz : z ∈ band f α β
  · obtain ⟨hV, hc⟩ := band_coord hf hin' hz
    rw [lap_rad hO (coord_diff hf) hF hV hc, src, ite_eq_left hV]
    have := norm_ne_zero_iff.2 hc
    field_simp
  · have h5 : rad (flat V) (coord f) F =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(band_compact hf hin').isClosed.isOpen_compl.mem_nhds hz] with y hy using h0 y hy
    have h6 : src (flat V) (coord f) (deriv (deriv F)) z = 0 := by
      by_cases hV : z ∈ flat V
      · simp [src, off_support (tsupport_dd hs) fun h => hz (mem_band hf hα hV h)]
      · simp [src, hV]
    rw [(InnerProductSpace.laplacian_congr_nhds h5).eq_of_nhds, h6]
    simp [Lib.N37_3Cy.laplacian_eq_ffC]

/-- The radial cutoff. -/
def cut (d x : ℝ) : ℝ := Real.smoothTransition ((2 * d - x) / (d / 2))

theorem cut_smooth (d : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cut d) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem cut_one {d x : ℝ} (hd : 0 < d) (hx : x ≤ 3 / 2 * d) : cut d x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

theorem cut_zero {d x : ℝ} (hd : 0 < d) (hx : 2 * d ≤ x) : cut d x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem dd_smooth {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv F)) :=
  (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hF).2).2

theorem dd_congr {F G : ℝ → ℝ} {x : ℝ} (h : F =ᶠ[𝓝 x] G) :
    deriv (deriv F) x = deriv (deriv G) x := h.deriv.deriv_eq

theorem dd_const (a x : ℝ) : deriv (deriv fun _ : ℝ => a) x = 0 := by simp

theorem dd_cut_supp {d : ℝ} (hd : 0 < d) : tsupport (deriv (deriv (cut d))) ⊆ Icc d (2 * d) := by
  refine closure_minimal (fun x hx => by_contra fun h => hx ?_) isClosed_Icc
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · rw [dd_congr (G := fun _ => 1) (by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact cut_one hd (by have : y < d := hy; linarith)), dd_const]
  · rw [dd_congr (G := fun _ => 0) (by
      filter_upwards [Ioi_mem_nhds h] with y hy using cut_zero hd (le_of_lt hy)), dd_const]

theorem ramp_supp {d : ℝ} (hd : 0 < d) (P : Profiles d) (n : ℕ) :
    tsupport (fun x => P.G n x * cut d x) ⊆ Icc (P.a n / 2) (2 * d) := by
  refine closure_minimal (fun x hx => by_contra fun h => hx ?_) isClosed_Icc
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · simp [P.low n x h.le]
  · simp [cut_zero hd h.le]

theorem ramp_dd {d : ℝ} (hd : 0 < d) (P : Profiles d) (n : ℕ) (x : ℝ) :
    deriv (deriv fun x => P.G n x * cut d x) x =
      P.b₁ n x - P.b₂ n x + deriv (deriv (cut d)) x := by
  have hs := P.small n
  have hp := P.t_pos n
  have hsep := P.separated n
  by_cases hx : x < 3 / 2 * d
  · have h1 : (fun x => P.G n x * cut d x) =ᶠ[𝓝 x] P.G n := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [cut_one hd (le_of_lt hy), mul_one]
    have h2 : cut d =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds hx] with y hy using cut_one hd (le_of_lt hy)
    rw [dd_congr h1, dd_congr h2, dd_const, P.second, add_zero]
  · have h3 : 2 * P.t n < x := by linarith
    have h1 : (fun x => P.G n x * cut d x) =ᶠ[𝓝 x] cut d := by
      filter_upwards [Ioi_mem_nhds h3] with y hy
      rw [P.high n y (le_of_lt hy), one_mul]
    rw [dd_congr h1, off_support (P.supp_b₁ n) fun h => by linarith [h.2],
      off_support (P.supp_b₂ n) fun h => by linarith [h.2]]
    ring

/-- The tests are eventually one on compact sets near the complement. -/
theorem reaches (hf : Extended f disc V) {A : Window} {B : Window} (hB : points B = flat V) {d : ℝ}
    (hd : 0 < d) (P : Profiles d) (θ : ℕ → LQGMetric.MarkovZB.zsSub (points A))
    (hθ : ∀ n z, (θ n).1 z = rad (flat V) (coord f) (fun x => P.G n x * cut d x) z) :
    Reaches A B θ := by
  have hr : Real.exp (-d) < 1 := exp_lt (by linarith)
  let Q : Set Sph := (fun w : ℂ => f (pt w)) '' Metric.closedBall 0 (Real.exp (-d))
  have hQ : IsCompact Q := (isCompact_closedBall _ _).image_of_continuousOn
    ((chart_cont hf).mono (Metric.closedBall_subset_closedBall hr.le))
  have hQV : Q ⊆ V := by
    rintro _ ⟨w, hw, rfl⟩
    exact disc_in hf ((mem_closedBall_zero_iff.1 hw).trans_lt hr)
  refine ⟨Qᶜ, hQ.isClosed.isOpen_compl, ?_, fun L hL hLN hLB => ?_⟩
  · refine (closure_minimal ?_ hf.1.2.1.1.isClosed_compl).trans (compl_subset_compl.2 hQV)
    rintro _ ⟨z, hz, rfl⟩ h
    exact hz (hB ▸ h)
  · rw [hB] at hLB
    have hn : ∀ z ∈ L, Real.exp (-d) < ‖coord f z‖ := fun z hz => by
      by_contra h
      exact hLN ⟨z, hz, rfl⟩ ⟨coord f z, mem_closedBall_zero_iff.2 (not_lt.1 h),
        (coord_spec hf (hLB hz)).2⟩
    have hpos : ∀ z ∈ L, 0 < dep (coord f) z ∧ dep (coord f) z < d := fun z hz => by
      have h1 := (Real.exp_pos _).trans (hn z hz)
      have h2 := Real.log_neg h1 (coord_spec hf (hLB hz)).1
      have h3 := (Real.lt_log_iff_exp_lt h1).2 (hn z hz)
      unfold dep
      constructor <;> linarith
    have hc : ContinuousOn (dep (coord f)) L := fun z hz =>
      (dep_smooth (flat_open hf.1.2.1.1) (coord_diff hf) (hLB hz)
        (norm_pos_iff.1 ((Real.exp_pos _).trans (hn z hz)))).continuousAt.continuousWithinAt
    obtain ⟨m, hm, hmL⟩ : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ L, m ≤ dep (coord f) z := by
      rcases L.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, fun z hz => hz.elim⟩
      · obtain ⟨z₀, hz₀, h⟩ := hL.exists_isMinOn hne hc
        exact ⟨_, (hpos z₀ hz₀).1, fun z hz => h hz⟩
    have ht := P.t_zero.const_mul 2
    rw [mul_zero] at ht
    filter_upwards [ht.eventually_lt_const hm] with n hn' z hz
    rw [hθ, rad, ite_eq_left (hLB hz), P.high n _ (hn'.le.trans (hmL z hz)),
      cut_one hd (by linarith [(hpos z hz).2]), one_mul]

/-- **P1319.Gap3**: the geometric composition. -/
theorem Gap3_of : CriticalFK.P1319.Gap3 := by
  intro W W₂ s s₂ hW hW₂ hK
  have hf := (sideChart_spec hW₂ s₂).1
  have hU : IsOpen (W.side s) := (P209.sides hW s).openA
  rw [closure_opp hW₂] at hK
  obtain ⟨ρ, h0, h1, hcol⟩ := inner_collar (F := sideChart W₂ s₂) (S := (W₂.side s₂)ᶜ)
    (by rwa [compl_compl]) hU hK
  have hB : points (sideWindow W₂ s₂) = flat (W₂.side s₂) := P206.points_side W₂ s₂
  have hA : ∀ w : ℂ, ρ < ‖w‖ → ‖w‖ < 1 → w ∈ finDisc (sideChart W₂ s₂) ∧
      localCoord (sideChart W₂ s₂) w ∈ points (sideWindow W s ⊓ sideWindow W₂ s₂) := by
    intro w hw hw'
    obtain ⟨h2, h3⟩ := hcol w hw hw'
    refine ⟨h2, ?_, ?_⟩
    · show _ ∈ points (sideWindow W s)
      rw [P206.points_side]; exact h3.1
    · show _ ∈ points (sideWindow W₂ s₂)
      rw [P206.points_side]; exact not_not.1 h3.2
  obtain ⟨d, hd, hdρ⟩ : ∃ d : ℝ, 0 < d ∧ ρ < Real.exp (-(2 * d)) := by
    have h2 : (0 : ℝ) < (ρ + 1) / 2 := by linarith
    have h3 : Real.log ((ρ + 1) / 2) < 0 := Real.log_neg h2 (by linarith)
    refine ⟨-Real.log ((ρ + 1) / 2) / 2, by linarith, ?_⟩
    rw [show -(2 * (-Real.log ((ρ + 1) / 2) / 2)) = Real.log ((ρ + 1) / 2) by ring, Real.exp_log h2]
    linarith
  have hin : ∀ {α β : ℝ}, 0 < α → β ≤ 2 * d → ∀ w : ℂ, Real.exp (-β) ≤ ‖w‖ → ‖w‖ ≤ Real.exp (-α) →
      w ∈ finDisc (sideChart W₂ s₂) ∧
      localCoord (sideChart W₂ s₂) w ∈ points (sideWindow W s ⊓ sideWindow W₂ s₂) :=
    fun hα hβ w hw hw' => hA w (hdρ.trans_le ((Real.exp_le_exp.2 (by linarith)).trans hw))
      (hw'.trans_lt (exp_lt (by linarith)))
  refine ⟨d, hd, fun P => ?_⟩
  have hsm := P.small
  have hap := P.a_pos
  have hsep := P.separated
  have htp := P.t_pos
  choose θ hθ hlap using fun n => exists_rad hf (half_pos (hap n)) (hin (half_pos (hap n)) le_rfl)
    ((P.smooth_G n).mul (cut_smooth d)) (ramp_supp hd P n)
  choose μ hμ hμs using fun n => exists_src hf (htp n) (hin (htp n) (by linarith [hsm n]))
    (P.smooth_b₂ n) (P.supp_b₂ n)
  choose ν hν hνs using fun n => exists_src hf (hap n)
    (hin (hap n) (by linarith [hsm n, hsep n, htp n])) (P.smooth_b₁ n) (P.supp_b₁ n)
  have hns : tsupport (fun x => -deriv (deriv (cut d)) x) ⊆ Icc d (2 * d) := by
    refine closure_minimal (fun x hx => dd_cut_supp hd (subset_tsupport _ ?_)) isClosed_Icc
    exact fun h => hx (by simp [h])
  obtain ⟨r, hr, hrs⟩ := exists_src hf hd (hin hd le_rfl) (dd_smooth (cut_smooth d)).neg hns
  have hsrc : ∀ b z, src (flat (W₂.side s₂)) (coord (sideChart W₂ s₂)) b z = source W₂ s₂ b z := by
    intro b z
    unfold src source
    rw [hB]
    rfl
  refine ⟨θ, μ, ν, r, ⟨hμs, hνs, hrs, fun n z => ?_, fun n => ?_, fun n z => ?_, ?_⟩⟩
  · rw [hμ, hsrc]
    exact source_nonneg W₂ s₂ (P.nonneg_b₂ n) z
  · ext z
    show lap (θ n) z = μ n z - ν n z + r z
    rw [hlap, hμ, hν, hr]
    unfold src
    split_ifs
    · rw [ramp_dd hd P n]
      ring
    · simp
  · rw [hν, hsrc]
  · exact reaches hf hB hd P θ hθ

#print axioms Gap3_of
end CriticalFK.P1369
