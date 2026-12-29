import QuantumZipper.Proofs.RS.TraceMain
import QuantumZipper.Proofs.RS.KoebeLoewnerTime

/-!
# P860: steps in time and height for `G ∘ f̂_t`, `G` injective and holomorphic on the half-plane

The proofs are those of `RS.kd_time_step` and of `P302VarStep` (there `G` is the identity).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology QuantumZipper QuantumZipper.RS QuantumZipper.CA QuantumZipper.CA.Koebe UnzipInvariance

namespace CriticalFK.P860

/-- Hölder of every exponent below `1/2`. -/
def Hol (W : ℝ → ℝ) (N : ℕ) : Prop := ∀ a < (1 / 2 : ℝ), ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ s ∈ Icc (0 : ℝ) N, ∀ t ∈ Icc (0 : ℝ) N,
  |s - t| ≤ 1 / 2 → |W s - W t| ≤ Ch * |s - t| ^ a

/-- `G ∘ f̂_t` -/
def FG (G : ℂ → ℂ) (W : ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ := G (fwdMapInv W t z)

variable {G : ℂ → ℂ} {W : ℝ → ℝ}

theorem diffAt_FG (hGd : DifferentiableOn ℂ G H) (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : z ∈ H) : DifferentiableAt ℂ (FG G W t) z :=
  ((hGd _ (fwdMapInv_mem_H hW hW0 ht hz)).differentiableAt (isOpen_H.mem_nhds (fwdMapInv_mem_H hW hW0 ht hz))).comp z
    (differentiableAt_fwdMapInv hW hW0 ht hz)

theorem diffOn_FG (hGd : DifferentiableOn ℂ G H) (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableOn ℂ (FG G W t) {z : ℂ | 0 < z.im} := fun _ hz => (diffAt_FG hGd hW hW0 ht hz).differentiableWithinAt

theorem injOn_FG (hGi : InjOn G H) (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    InjOn (FG G W t) {z : ℂ | 0 < z.im} := fun _ h₁ _ h₂ h =>
  injOn_fwdMapInv hW hW0 ht h₁ h₂ (hGi (fwdMapInv_mem_H hW hW0 ht h₁) (fwdMapInv_mem_H hW hW0 ht h₂) h)

/-- The step in time for one uncentred point. -/
theorem kdG : ∃ C : ℝ, 1 ≤ C ∧ ∀ G : ℂ → ℂ, DifferentiableOn ℂ G H → InjOn G H → ∀ W : ℝ → ℝ, Continuous W → W 0 = 0 →
    ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ w : ℂ, 0 < w.im → s ≤ w.im ^ 2 →
      ‖deriv (FG G W (t + s)) (w - ((W (t + s) - W t : ℝ) : ℂ))‖ ≤
          C * ‖deriv (FG G W t) w‖ ∧
      ‖deriv (FG G W t) w‖ ≤
          C * ‖deriv (FG G W (t + s)) (w - ((W (t + s) - W t : ℝ) : ℂ))‖ ∧
      ‖FG G W (t + s) (w - ((W (t + s) - W t : ℝ) : ℂ)) - FG G W t w‖ ≤
          C * w.im * ‖deriv (FG G W t) w‖ := by
  set K := koebeStepConst with hK
  have hK1 : 1 ≤ K := one_le_koebeStepConst
  have hE1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hE2 : 2 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hK5 : 1 ≤ K ^ 5 := one_le_pow₀ hK1
  refine ⟨K ^ 5 * Real.exp 2, by nlinarith, fun G hGd hGi W hW hW0 t s ht hs w hw hsw => ?_⟩
  set y := w.im with hy
  set w' : ℂ := w - ((W (t + s) - W t : ℝ) : ℂ) with hw'
  have hw'H : w' ∈ H := by
    show 0 < w'.im
    simpa [hw'] using hw
  have hw'im : w'.im = y := by simp [hw', hy]
  set Ws := shiftDrive W t with hWs
  have hWsc : Continuous Ws := continuous_shiftDrive hW t
  have hWs0 : Ws 0 = 0 := shiftDrive_zero W t
  set V : ℝ → ℝ := fun r => Ws (s - r) - Ws s with hV
  have hVc : Continuous V := by rw [hV]; fun_prop
  set φ := fwdMapInv Ws s with hφ
  -- `φ` is the short reverse flow near `w'`
  have hφeq : φ =ᶠ[𝓝 w'] revMap V s :=
    eventually_of_mem (isOpen_H.mem_nhds hw'H) fun z hz =>
      fwdMapInv_eq_revMap_timeRev Ws hWsc hWs0 hs hz
  have hφw' : φ w' = revMap V s w' := hφeq.eq_of_nhds
  have hVs : V s = -(W (t + s) - W t) := by simp [hV, hWs, shiftDrive]
  have hdisp : ‖φ w' - w‖ ≤ 2 * s / y := by
    have h := norm_revMap_sub_self_add_le hVc hs hw'H
    rw [hVs, hw'im, ← hφw'] at h
    have e : φ w' - w' + ((-(W (t + s) - W t) : ℝ) : ℂ) = φ w' - w := by
      rw [hw']; push_cast; ring
    rwa [e] at h
  have hφim : y ≤ (φ w').im := by
    rw [hφw', ← hw'im]; exact im_le_im_revMap V hVc w' hw'H hs
  have hdφ : deriv φ w' = deriv (revMap V s) w' := hφeq.deriv_eq
  obtain ⟨hφlo, hφhi⟩ := norm_deriv_revMap_bounds hVc hs hw'H
  rw [← hdφ, hw'im] at hφlo hφhi
  have hq : 2 * s / y ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hφlo' : Real.exp (-2) ≤ ‖deriv φ w'‖ :=
    (Real.exp_le_exp.2 (by linarith)).trans hφlo
  have hφhi' : ‖deriv φ w'‖ ≤ Real.exp 2 := hφhi.trans (Real.exp_le_exp.2 hq)
  -- the flow property and the chain rule
  have hflow : FG G W (t + s) =ᶠ[𝓝 w'] fun z => FG G W t (φ z) :=
    eventually_of_mem (isOpen_H.mem_nhds hw'H) fun z hz =>
      congrArg G (fwdMapInv_add_shift hW hW0 ht hs hz)
  have hφH : φ w' ∈ H := fwdMapInv_mem_H hWsc hWs0 hs hw'H
  have hderiv : deriv (FG G W (t + s)) w' = deriv (FG G W t) (φ w') * deriv φ w' := by
    rw [hflow.deriv_eq]
    exact deriv_comp (h₂ := FG G W t) (h := φ) w'
      (diffAt_FG hGd hW hW0 ht hφH) (differentiableAt_fwdMapInv hWsc hWs0 hs hw'H)
  have hval : FG G W (t + s) w' = FG G W t (φ w') := hflow.eq_of_nhds
  -- Koebe along the segment from `w` to `φ w'`
  have hy0 : 0 < y := hw
  have hseg : ‖φ w' - w‖ ≤ 2 * y := by
    refine hdisp.trans ?_
    rw [div_le_iff₀ hy0]; nlinarith
  obtain ⟨c1, c2, c3⟩ := koebe_segment_chain (diffOn_FG hGd hW hW0 ht)
    (injOn_FG hGi hW hW0 ht) hy0 le_rfl hφim hseg
  rw [← hK] at c1 c2 c3
  set A := ‖deriv (FG G W t) w‖ with hA
  set Bb := ‖deriv (FG G W t) (φ w')‖ with hBb
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ Bb := norm_nonneg _
  have hK0 : 0 ≤ K := by linarith
  have hK4 : K ^ 4 ≤ K ^ 5 := pow_le_pow_right₀ hK1 (by norm_num)
  have hEm : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hderiv, norm_mul]
    calc Bb * ‖deriv φ w'‖ ≤ (K ^ 4 * A) * Real.exp 2 :=
          mul_le_mul c1 hφhi' (norm_nonneg _) (by positivity)
      _ ≤ (K ^ 5 * A) * Real.exp 2 := by gcongr
      _ = K ^ 5 * Real.exp 2 * A := by ring
  · rw [hderiv, norm_mul]
    have hBle : Bb ≤ Real.exp 2 * (Bb * ‖deriv φ w'‖) := by
      calc Bb = Real.exp 2 * (Bb * Real.exp (-2)) := by
            rw [mul_comm Bb, ← mul_assoc, mul_comm (Real.exp 2), hEm, one_mul]
        _ ≤ Real.exp 2 * (Bb * ‖deriv φ w'‖) := by gcongr
    calc A ≤ K ^ 4 * Bb := c2
      _ ≤ K ^ 5 * (Real.exp 2 * (Bb * ‖deriv φ w'‖)) :=
          mul_le_mul hK4 hBle hB0 (by positivity)
      _ = K ^ 5 * Real.exp 2 * (Bb * ‖deriv φ w'‖) := by ring
  · rw [hval]
    calc ‖FG G W t (φ w') - FG G W t w‖ ≤ 2 * y * K ^ 5 * A := c3
      _ ≤ Real.exp 2 * y * K ^ 5 * A := by gcongr
      _ = K ^ 5 * Real.exp 2 * y * A := by ring


/-- `G(f̂_t(iy))` -/
def tipG (G : ℂ → ℂ) (W : ℝ → ℝ) (t y : ℝ) : ℂ := FG G W t (y * Complex.I)

/-- `y |(G ∘ f̂_t)'(iy)|` -/
def sizG (G : ℂ → ℂ) (W : ℝ → ℝ) (t y : ℝ) : ℝ := y * ‖deriv (FG G W t) (y * Complex.I)‖

theorem sizG_nonneg (G : ℂ → ℂ) (W : ℝ → ℝ) (t : ℝ) {y : ℝ} (hy : 0 < y) : 0 ≤ sizG G W t y := by unfold sizG; positivity

/-- The horizontal step at one time, and the comparison of the derivatives. -/
theorem horizontalG : ∃ A : ℝ, 1 ≤ A ∧ ∀ G : ℂ → ℂ, DifferentiableOn ℂ G H → InjOn G H → ∀ W : ℝ → ℝ, Continuous W → W 0 = 0 → ∀ t y Δ : ℝ, 0 ≤ t → 0 < y →
    ‖tipG G W t y - FG G W t (y * Complex.I - (Δ : ℂ))‖ ≤ A * (1 + (Δ / y) ^ 2) ^ A * sizG G W t y ∧
    sizG G W t y ≤ A * (1 + (Δ / y) ^ 2) ^ A * (y * ‖deriv (FG G W t) (y * Complex.I - (Δ : ℂ))‖) ∧
    ‖deriv (FG G W t) (y * Complex.I - (Δ : ℂ))‖ * y ≤ A * (1 + (Δ / y) ^ 2) ^ A * sizG G W t y := by
  obtain ⟨A, hA, hdist⟩ := kd_distortion
  refine ⟨A + 1, by linarith, fun G hGd hGi W hW hW0 t y Δ ht hy => ?_⟩
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hd := diffOn_FG hGd hW hW0 ht
  have hi := injOn_FG hGi hW hW0 ht
  have hX : (1 : ℝ) ≤ 1 + (Δ / y) ^ 2 := by nlinarith [sq_nonneg (Δ / y)]
  have hXA : (1 + (Δ / y) ^ 2) ^ A ≤ (1 + (Δ / y) ^ 2) ^ (A + 1) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  set D := ‖deriv (FG G W t) (y * Complex.I)‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  have hz' : (y : ℂ) * (((-(Δ / y) : ℝ) : ℂ) + Complex.I) = y * Complex.I - (Δ : ℂ) := by
    push_cast; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · clear hz'
    set S : Set ℂ := segment ℝ ((y : ℂ) * Complex.I - (Δ : ℂ)) (y * Complex.I)
    have hSm : ∀ z ∈ S, ∃ x : ℝ, |x| ≤ |Δ| ∧ z = (x : ℂ) + y * Complex.I := by
      rintro z ⟨p, q, hp, hq, hpq, rfl⟩
      refine ⟨-(p * Δ), ?_, ?_⟩
      · rw [abs_neg, abs_mul, abs_of_nonneg hp]
        nlinarith [abs_nonneg Δ]
      · have hq' : (q : ℂ) = 1 - p := by rw [eq_sub_iff_add_eq', ← Complex.ofReal_add, hpq, Complex.ofReal_one]
        simp only [Complex.real_smul, hq']
        push_cast; ring
    have hder : ∀ z ∈ S, ‖deriv (FG G W t) z‖ ≤ A * (1 + (Δ / y) ^ 2) ^ A * D := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := hSm z hz
      have hz' : (x : ℂ) + y * Complex.I = (y : ℂ) * (((x / y : ℝ) : ℂ) + Complex.I) := by
        push_cast; field_simp
      rw [hz']
      refine ((hdist _ hd hi y hy (x / y)).2.1).trans ?_
      have : (x / y) ^ 2 ≤ (Δ / y) ^ 2 := by
        rw [div_pow, div_pow]; exact div_le_div_of_nonneg_right (sq_le_sq.2 hx) (by positivity)
      gcongr
    have hmv := (convex_segment ((y : ℂ) * Complex.I - (Δ : ℂ)) (y * Complex.I)).norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℂ) (f := FG G W t) (fun z hz => by
        obtain ⟨x, -, rfl⟩ := hSm z hz
        exact diffAt_FG hGd hW hW0 ht (show 0 < ((x : ℂ) + y * Complex.I).im by simp [hy]))
      hder (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs] at hmv
    have hΔ : |Δ| ≤ y * (1 + (Δ / y) ^ 2) := by
      have h1 : |Δ| = y * |Δ / y| := by rw [abs_div, abs_of_pos hy]; field_simp
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ hy.le
      rw [← sq_abs (Δ / y)]
      nlinarith [sq_nonneg (|Δ / y| - 1), abs_nonneg (Δ / y)]
    refine hmv.trans ?_
    calc A * (1 + (Δ / y) ^ 2) ^ A * D * |Δ| ≤ A * (1 + (Δ / y) ^ 2) ^ A * D * (y * (1 + (Δ / y) ^ 2)) := by gcongr
      _ = A * (1 + (Δ / y) ^ 2) ^ (A + 1) * (y * D) := by rw [Real.rpow_add_one (by positivity)]; ring
      _ ≤ (A + 1) * (1 + (Δ / y) ^ 2) ^ (A + 1) * (y * D) := by gcongr; linarith
  · have h1 := (hdist _ hd hi y hy (-(Δ / y))).2.2
    rw [hz', neg_sq] at h1
    unfold sizG
    calc y * D ≤ y * (A * (1 + (Δ / y) ^ 2) ^ A * ‖deriv (FG G W t) (y * Complex.I - (Δ : ℂ))‖) := by gcongr
      _ ≤ y * ((A + 1) * (1 + (Δ / y) ^ 2) ^ (A + 1) * ‖deriv (FG G W t) (y * Complex.I - (Δ : ℂ))‖) := by
          gcongr; linarith
      _ = _ := by ring
  · have h1 := (hdist _ hd hi y hy (-(Δ / y))).2.1
    rw [hz', neg_sq] at h1
    unfold sizG
    calc _ ≤ (A * (1 + (Δ / y) ^ 2) ^ A * D) * y := by gcongr
      _ ≤ ((A + 1) * (1 + (Δ / y) ^ 2) ^ (A + 1) * D) * y := by gcongr; linarith
      _ = _ := by ring

/-- **The step in time.** -/
theorem time_stepG : ∃ A : ℝ, 1 ≤ A ∧ ∀ G : ℂ → ℂ, DifferentiableOn ℂ G H → InjOn G H → ∀ W : ℝ → ℝ, Continuous W → W 0 = 0 → ∀ s t y : ℝ, 0 ≤ s → 0 ≤ t → 0 < y →
    |s - t| ≤ y ^ 2 → ‖tipG G W s y - tipG G W t y‖ ≤ A * (1 + ((W s - W t) / y) ^ 2) ^ A * sizG G W t y := by
  obtain ⟨A₁, hA₁, hstep⟩ := kdG
  obtain ⟨A₂, hA₂, hhor⟩ := horizontalG
  have hAA : 1 ≤ A₁ ^ 2 * A₂ ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA₁) (one_le_pow₀ hA₂)
  have q1 : A₁ ≤ A₁ ^ 2 * A₂ ^ 2 := by nlinarith [one_le_pow₀ hA₂ (n := 2), sq_nonneg A₁]
  have q2 : A₂ ^ 2 * A₁ ≤ A₁ ^ 2 * A₂ ^ 2 := by nlinarith [sq_nonneg A₂]
  have q3 : A₂ ≤ A₁ ^ 2 * A₂ ^ 2 := by nlinarith [one_le_pow₀ hA₁ (n := 2), sq_nonneg A₂]
  have q4 : A₁ ^ 2 * A₂ ≤ A₁ ^ 2 * A₂ ^ 2 := by nlinarith [sq_nonneg A₁]
  refine ⟨2 * (A₁ ^ 2 * A₂ ^ 2) + 2 * A₂, by linarith, fun G hGd hGi W hW hW0 s t y hs ht hy hst => ?_⟩
  set A := 2 * (A₁ ^ 2 * A₂ ^ 2) + 2 * A₂ with hA
  have him : ((y : ℂ) * Complex.I).im = y := by simp
  set X := 1 + ((W s - W t) / y) ^ 2 with hXd
  have hX : (1 : ℝ) ≤ X := by nlinarith [sq_nonneg ((W s - W t) / y)]
  have hX0 : 0 < X := by linarith
  have hx1 : (1 : ℝ) ≤ X ^ A := Real.one_le_rpow hX (by linarith)
  have hx2 : X ^ A₂ ≤ X ^ A := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hx3 : X ^ A₂ * X ^ A₂ ≤ X ^ A := by
    rw [← Real.rpow_add hX0]; exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hb := sizG_nonneg G W t hy
  rcases le_total t s with h | h
  · -- the step forward from `t`
    obtain ⟨h', rfl⟩ : ∃ h' : ℝ, s = t + h' := ⟨s - t, by ring⟩
    have hh : 0 ≤ h' := by linarith
    rw [add_sub_cancel_left, abs_of_nonneg hh] at hst
    obtain ⟨e1, -, e3⟩ := hstep G hGd hGi W hW hW0 t h' ht hh (y * Complex.I) (by rwa [him]) (by rwa [him])
    rw [him] at e3
    obtain ⟨e4, e5, -⟩ := hhor G hGd hGi W hW hW0 (t + h') y (W (t + h') - W t) hs hy
    have e6 : sizG G W (t + h') y ≤ A₂ * X ^ A₂ * (A₁ * sizG G W t y) := by
      refine e5.trans ?_
      have : y * ‖deriv (FG G W (t + h')) (y * Complex.I - ((W (t + h') - W t : ℝ) : ℂ))‖ ≤ A₁ * sizG G W t y := by
        unfold sizG; nlinarith [mul_le_mul_of_nonneg_left e1 hy.le]
      gcongr
    calc ‖tipG G W (t + h') y - tipG G W t y‖
        ≤ ‖tipG G W (t + h') y - FG G W (t + h') (y * Complex.I - ((W (t + h') - W t : ℝ) : ℂ))‖ +
          ‖FG G W (t + h') (y * Complex.I - ((W (t + h') - W t : ℝ) : ℂ)) - tipG G W t y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ A₂ * X ^ A₂ * (A₂ * X ^ A₂ * (A₁ * sizG G W t y)) + A₁ * y * ‖deriv (FG G W t) (y * Complex.I)‖ :=
          add_le_add (e4.trans (by gcongr)) e3
      _ = A₂ ^ 2 * A₁ * (X ^ A₂ * X ^ A₂) * sizG G W t y + A₁ * 1 * sizG G W t y := by unfold sizG; ring
      _ ≤ (A₁ ^ 2 * A₂ ^ 2) * X ^ A * sizG G W t y + (A₁ ^ 2 * A₂ ^ 2) * X ^ A * sizG G W t y := by gcongr
      _ = (2 * (A₁ ^ 2 * A₂ ^ 2)) * X ^ A * sizG G W t y := by ring
      _ ≤ A * X ^ A * sizG G W t y := by gcongr; linarith
  · -- the step forward from `s`
    obtain ⟨h', rfl⟩ : ∃ h' : ℝ, t = s + h' := ⟨t - s, by ring⟩
    have hh : 0 ≤ h' := by linarith
    rw [abs_sub_comm, add_sub_cancel_left, abs_of_nonneg hh] at hst
    obtain ⟨-, e2, e3⟩ := hstep G hGd hGi W hW hW0 s h' hs hh (y * Complex.I) (by rwa [him]) (by rwa [him])
    rw [him] at e3
    obtain ⟨e4, -, e6⟩ := hhor G hGd hGi W hW hW0 (s + h') y (W (s + h') - W s) ht hy
    have hXe : 1 + ((W (s + h') - W s) / y) ^ 2 = X := by rw [hXd]; ring
    rw [hXe] at e4 e6
    calc ‖tipG G W s y - tipG G W (s + h') y‖
        ≤ ‖tipG G W s y - FG G W (s + h') (y * Complex.I - ((W (s + h') - W s : ℝ) : ℂ))‖ +
          ‖FG G W (s + h') (y * Complex.I - ((W (s + h') - W s : ℝ) : ℂ)) - tipG G W (s + h') y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ A₁ * y * (A₁ * ‖deriv (FG G W (s + h')) (y * Complex.I - ((W (s + h') - W s : ℝ) : ℂ))‖) + A₂ * X ^ A₂ * sizG G W (s + h') y := by
          refine add_le_add ?_ ?_
          · rw [norm_sub_rev]; exact e3.trans (by gcongr)
          · rw [norm_sub_rev]; exact e4
      _ = A₁ ^ 2 * (‖deriv (FG G W (s + h')) (y * Complex.I - ((W (s + h') - W s : ℝ) : ℂ))‖ * y) + A₂ * X ^ A₂ * sizG G W (s + h') y := by ring
      _ ≤ A₁ ^ 2 * (A₂ * X ^ A₂ * sizG G W (s + h') y) + A₂ * X ^ A₂ * sizG G W (s + h') y := by gcongr
      _ = A₁ ^ 2 * A₂ * X ^ A₂ * sizG G W (s + h') y + A₂ * X ^ A₂ * sizG G W (s + h') y := by ring
      _ ≤ (A₁ ^ 2 * A₂ ^ 2) * X ^ A * sizG G W (s + h') y + (A₁ ^ 2 * A₂ ^ 2) * X ^ A * sizG G W (s + h') y := by gcongr
      _ = (2 * (A₁ ^ 2 * A₂ ^ 2)) * X ^ A * sizG G W (s + h') y := by ring
      _ ≤ A * X ^ A * sizG G W (s + h') y := by gcongr; linarith

/-- **The step in height.** -/
theorem height_stepG : ∃ A : ℝ, 1 ≤ A ∧ ∀ G : ℂ → ℂ, DifferentiableOn ℂ G H → InjOn G H → ∀ W : ℝ → ℝ, Continuous W → W 0 = 0 → ∀ t y : ℝ, 0 ≤ t → 0 < y →
    ‖tipG G W t (y / 2) - tipG G W t y‖ ≤ A * sizG G W t y ∧ sizG G W t y ≤ A * sizG G W t (y / 2) := by
  obtain ⟨A, hA, hdist⟩ := kd_distortion
  refine ⟨2 * A, by linarith, fun G hGd hGi W hW hW0 t y ht hy => ?_⟩
  have hd := diffOn_FG hGd hW hW0 ht
  have hi := injOn_FG hGi hW hW0 ht
  constructor
  · set S : Set ℂ := segment ℝ (((y / 2 : ℝ) : ℂ) * Complex.I) (y * Complex.I)
    have hSm : ∀ z ∈ S, ∃ s ∈ Icc (1 / 2 : ℝ) 2, z = ((s * y : ℝ) : ℂ) * Complex.I := by
      rintro z ⟨p, q, hp, hq, hpq, rfl⟩
      refine ⟨p / 2 + q, ⟨by linarith, by linarith⟩, ?_⟩
      simp only [Complex.real_smul]
      push_cast; ring
    have hder : ∀ z ∈ S, ‖deriv (FG G W t) z‖ ≤ A * ‖deriv (FG G W t) (y * Complex.I)‖ := by
      intro z hz
      obtain ⟨s, hs, rfl⟩ := hSm z hz
      exact ((hdist _ hd hi y hy 0).1 s hs).1
    have hmv := (convex_segment (((y / 2 : ℝ) : ℂ) * Complex.I) (y * Complex.I)).norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℂ) (f := FG G W t) (fun z hz => by
        obtain ⟨s, hs, rfl⟩ := hSm z hz
        refine diffAt_FG hGd hW hW0 ht (show 0 < (((s * y : ℝ) : ℂ) * Complex.I).im from ?_)
        have : 0 < s * y := mul_pos (by linarith [hs.1]) hy
        simpa using this)
      hder (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    refine hmv.trans ?_
    have h1 : ‖((y / 2 : ℝ) : ℂ) * Complex.I - (y : ℂ) * Complex.I‖ = y / 2 := by
      rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show y / 2 - y = -(y / 2) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [h1]
    unfold sizG
    have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ A) (norm_nonneg (deriv (FG G W t) (y * Complex.I)))) hy.le
    nlinarith
  · have h1 := ((hdist _ hd hi (y / 2) (by positivity) 0).1 2 ⟨by norm_num, le_rfl⟩).1
    rw [show 2 * (y / 2) = y by ring] at h1
    unfold sizG
    calc _ ≤ y * (A * ‖deriv (FG G W t) (((y / 2 : ℝ) : ℂ) * Complex.I)‖) := by gcongr
      _ = _ := by ring

end CriticalFK.P860
