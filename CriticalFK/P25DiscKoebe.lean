import CriticalFK.P25Disc

/-! P25: near the unit circle a univalent self-map of the disc stays away, in the pseudo-hyperbolic
sense, from its value at a given point (Koebe). -/
noncomputable section
open Set Filter Topology Metric Complex Real
namespace CriticalFK.P25.Disc

/-- The hyperbolic derivative of a self-map of the disc. -/
def hyp (ψ : ℂ → ℂ) (x : ℂ) : ℝ := ‖deriv ψ x‖ * (1 - ‖x‖ ^ 2) / (1 - ‖ψ x‖ ^ 2)

theorem quo_self (a : ℂ) : quo a a = 0 := by simp [quo]

theorem quo_neg_zero (x : ℂ) : quo (-x) 0 = x := by simp [quo]

theorem quo_neg_quo {x w : ℂ} (hx : ‖x‖ < 1) (hw : ‖w‖ ≤ 1) : quo (-x) (quo x w) = w := by
  have h0 := den_ne hx hw
  have h1 : 1 - (starRingEnd ℂ) x * x ≠ 0 := den_ne hx hx.le
  have h2 : (1 - (starRingEnd ℂ) x * w) + (starRingEnd ℂ) x * (w - x) ≠ 0 := by
    convert h1 using 1; ring
  simp only [quo, map_neg, neg_mul, sub_neg_eq_add]
  have h3 : 1 + (starRingEnd ℂ) x * ((w - x) / (1 - (starRingEnd ℂ) x * w)) =
      ((1 - (starRingEnd ℂ) x * w) + (starRingEnd ℂ) x * (w - x)) /
        (1 - (starRingEnd ℂ) x * w) := by field_simp
  have h4 : (w - x) / (1 - (starRingEnd ℂ) x * w) + x =
      (w * ((1 - (starRingEnd ℂ) x * w) + (starRingEnd ℂ) x * (w - x))) /
        (1 - (starRingEnd ℂ) x * w) := by
    rw [div_add' _ _ _ h0]; congr 1; ring
  rw [h3, h4, div_div_div_cancel_right₀ h0, mul_div_assoc, div_self h2, mul_one]

theorem quo_quo_neg {x w : ℂ} (hx : ‖x‖ < 1) (hw : ‖w‖ ≤ 1) : quo x (quo (-x) w) = w := by
  have := quo_neg_quo (x := -x) (w := w) (by simpa using hx) hw
  simpa using this

theorem quo_injOn {x : ℂ} (hx : ‖x‖ < 1) : InjOn (quo x) (ball 0 1) := by
  intro v hv w hw h
  rw [mem_ball_zero_iff] at hv hw
  rw [← quo_neg_quo hx hv.le, h, quo_neg_quo hx hw.le]

theorem hasDerivAt_quo {a b : ℂ} (h : 1 - (starRingEnd ℂ) a * b ≠ 0) :
    HasDerivAt (quo a) ((1 - (starRingEnd ℂ) a * a) / (1 - (starRingEnd ℂ) a * b) ^ 2) b := by
  have h1 : HasDerivAt (fun b : ℂ => b - a) 1 b := (hasDerivAt_id b).sub_const a
  have h2 : HasDerivAt (fun b : ℂ => 1 - (starRingEnd ℂ) a * b) (-((starRingEnd ℂ) a)) b := by
    simpa using ((hasDerivAt_id b).const_mul ((starRingEnd ℂ) a)).const_sub 1
  refine HasDerivAt.congr_deriv (f := quo a) (h1.div h2 h) ?_
  congr 1
  ring

theorem norm_one_sub {a : ℂ} (ha : ‖a‖ < 1) : ‖1 - (starRingEnd ℂ) a * a‖ = 1 - ‖a‖ ^ 2 := by
  have h : (1 : ℂ) - (starRingEnd ℂ) a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [h, Complex.norm_real, Real.norm_of_nonneg]
  nlinarith [norm_nonneg a]

theorem isOpen_image {g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hg : DifferentiableOn ℂ g s)
    (hi : InjOn g s) : IsOpen (g '' s) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have han := hg.analyticAt (hs.mem_nhds hz)
  rw [← han.hasStrictDerivAt.map_nhds_eq (QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn hs hg hi hz)]
  exact image_mem_map (hs.mem_nhds hz)

variable {ψ : ℂ → ℂ}

theorem sep (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hi : InjOn ψ (ball 0 1))
    (hm : MapsTo ψ (ball 0 1) (ball 0 1)) {x : ℂ} (hx : ‖x‖ < 1) {c : ℝ} (hc : 0 < c)
    (hD : c ≤ hyp ψ x) :
    ∃ R < 1, ∀ w : ℂ, R ≤ ‖w‖ → ‖w‖ < 1 → c / 96 ≤ ‖quo (ψ x) (ψ w)‖ := by
  have hxb : x ∈ ball (0 : ℂ) 1 := by simpa using hx
  have ha : ‖ψ x‖ < 1 := by simpa using hm hxb
  have hnx : ‖-x‖ < 1 := by simpa using hx
  set F : ℂ → ℂ := fun ζ => quo (ψ x) (ψ (quo (-x) ζ)) with hF
  have hin : MapsTo (quo (-x)) (ball 0 1) (ball 0 1) := fun ζ hζ => by
    rw [mem_ball_zero_iff] at hζ ⊢; exact quo_norm_lt hnx hζ
  have hda : ∀ b ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (quo (ψ x)) b := fun b hb =>
    (hasDerivAt_quo (den_ne ha (mem_ball_zero_iff.1 hb).le)).differentiableAt
  have hdx : ∀ b ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (quo (-x)) b := fun b hb =>
    (hasDerivAt_quo (den_ne hnx (mem_ball_zero_iff.1 hb).le)).differentiableAt
  have hψ : ∀ b ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ ψ b := fun b hb =>
    hd.differentiableAt (isOpen_ball.mem_nhds hb)
  have hFd : DifferentiableOn ℂ F (ball 0 1) := fun ζ hζ => by
    have e := DifferentiableAt.comp (g := quo (ψ x)) (f := ψ ∘ quo (-x)) ζ (hda _ (hm (hin hζ)))
      (DifferentiableAt.comp (g := ψ) ζ (hψ _ (hin hζ)) (hdx _ hζ))
    exact DifferentiableAt.differentiableWithinAt (f := F) e
  have hFi : InjOn F (ball 0 1) := fun v hv w hw h =>
    quo_injOn hnx hv hw (hi (hin hv) (hin hw) (quo_injOn ha (hm (hin hv)) (hm (hin hw)) h))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hF0 : F 0 = 0 := by simp only [hF, quo_neg_zero, quo_self]
  have hdF : ‖deriv F 0‖ = hyp ψ x := by
    have e1 := hasDerivAt_quo (a := -x) (b := 0) (den_ne hnx (by simp))
    have e2 : HasDerivAt ψ (deriv ψ x) (quo (-x) 0) := by
      rw [quo_neg_zero]; exact (hψ x hxb).hasDerivAt
    have e3 : HasDerivAt (quo (ψ x)) _ (ψ (quo (-x) 0)) :=
      hasDerivAt_quo (by rw [quo_neg_zero]; exact den_ne ha ha.le)
    have e4 := (e3.comp (0 : ℂ) (e2.comp (0 : ℂ) e1)).deriv
    have e5 : deriv F 0 = _ := e4
    have h5 := norm_one_sub ha
    have h6 := norm_one_sub hnx
    have h7 : 0 < 1 - ‖ψ x‖ ^ 2 := by nlinarith [norm_nonneg (ψ x)]
    rw [e5]
    simp only [norm_mul, norm_div, norm_pow, quo_neg_zero, h5, h6, mul_zero, sub_zero, norm_one,
      norm_neg, hyp]
    field_simp
  have hK := QuantumZipper.CA.Koebe.ball_subset_image_koebe hFd hFi
  rw [hF0, hdF, mul_one] at hK
  have hsub : closedBall (0 : ℂ) (c / 96) ⊆ F '' ball 0 1 := by
    refine subset_trans (closedBall_subset_ball ?_) hK
    simp only [QuantumZipper.CA.Koebe.koebeCovConst]
    linarith
  -- a compact part of the disc already covers
  obtain ⟨n, hn⟩ : ∃ n : ℕ, closedBall (0 : ℂ) (c / 96) ⊆ F '' ball 0 (1 - 1 / ((n : ℝ) + 2)) := by
    have hle : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2)) ≤ 1 := fun n => by
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    refine (isCompact_closedBall (0 : ℂ) (c / 96)).elim_directed_cover
      (fun n : ℕ => F '' ball 0 (1 - 1 / ((n : ℝ) + 2))) (fun n => ?_) ?_ ?_
    · have hs : ball (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) ⊆ ball 0 1 := ball_subset_ball (hle n)
      exact isOpen_image isOpen_ball (hFd.mono hs) (hFi.mono hs)
    · refine hsub.trans ?_
      rintro _ ⟨ζ, hζ, rfl⟩
      rw [mem_ball_zero_iff] at hζ
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖ζ‖))
      refine mem_iUnion.2 ⟨n, ζ, ?_, rfl⟩
      rw [mem_ball_zero_iff]
      have h1 : 0 < 1 - ‖ζ‖ := by linarith
      have h2 : 1 / ((n : ℝ) + 2) < 1 - ‖ζ‖ := by
        rw [div_lt_comm₀ (by positivity) h1]; linarith
      linarith
    · refine Monotone.directed_le fun n m hnm => image_mono (ball_subset_ball ?_)
      have : 1 / ((m : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) := by gcongr
      linarith
  set ρ : ℝ := 1 - 1 / ((n : ℝ) + 2) with hρ
  have hρ0 : 0 ≤ ρ := by
    have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    linarith
  have hρ1 : ρ < 1 := by have : 0 < 1 / ((n : ℝ) + 2) := by positivity
                         linarith
  -- points near the circle have large image under `quo x`
  have hx2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  set e : ℝ := (1 - ρ ^ 2) * (1 - ‖x‖ ^ 2) / 4 with he
  have he0 : 0 < e := by have : 0 < 1 - ρ ^ 2 := by nlinarith
                         positivity
  refine ⟨1 - e / 2, by linarith, fun w hw hw1 => ?_⟩
  by_contra hcon
  push Not at hcon
  have hwb : w ∈ ball (0 : ℂ) 1 := by simpa using hw1
  have hq : ‖quo x w‖ < 1 := quo_norm_lt hx hw1
  have hFw : F (quo x w) = quo (ψ x) (ψ w) := by simp only [hF, quo_neg_quo hx hw1.le]
  obtain ⟨ζ, hζ, hζw⟩ := hn (show quo (ψ x) (ψ w) ∈ closedBall (0 : ℂ) (c / 96) by
    rw [mem_closedBall_zero_iff]; exact hcon.le)
  have hζ' : ζ ∈ ball (0 : ℂ) 1 := ball_subset_ball hρ1.le hζ
  have hζq : ζ = quo x w := hFi hζ' (by simpa using hq) (hζw.trans hFw.symm)
  rw [mem_ball_zero_iff, hζq] at hζ
  have h1 := one_sub_sq_le (a := x) (b := w) hx hw1.le
  have h2 : 1 - ‖w‖ ^ 2 < e := by nlinarith [norm_nonneg w]
  have h3 : 4 * (1 - ‖w‖ ^ 2) / (1 - ‖x‖ ^ 2) < 1 - ρ ^ 2 := by
    rw [div_lt_iff₀ hx2]; rw [he] at h2; linarith
  nlinarith [norm_nonneg (quo x w)]

end CriticalFK.P25.Disc
