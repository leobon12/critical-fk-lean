import CriticalFK.P212Collar
import CriticalFK.P212Side

/-! P212: a connected set in a thin collar of the disk which avoids enough small sets joining the circle to the inner
disk is small. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
namespace CriticalFK.P212

/-- **A connected set in a thin collar which avoids enough of the sets `T k` is small.** -/
theorem collar_small {ε : ℝ} (hε : 0 < ε) {T : ℕ → Set ℂ}
    (hT : ∀ u ∈ sphere (0 : ℂ) 1, ∀ r > 0, ∃ k, ∃ A ⊆ T k, IsPreconnected A ∧ A ⊆ ball u r ∧
      (A ∩ ball 0 1).Nonempty ∧ (A ∩ sphere 0 1).Nonempty) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ M : ℕ, ∀ V ⊆ ball (0 : ℂ) 1, IsPathConnected V → Disjoint V (closedBall 0 ρ) →
      (∀ k < M, Disjoint V (T k)) → ∀ p ∈ V, ∀ q ∈ V, dist p q < ε := by
  set r := ε ^ 2 / 32 with hr
  have hr0 : 0 < r := by positivity
  choose! k A hA using fun u hu => hT u hu r hr0
  have hw : ∀ u ∈ sphere (0 : ℂ) 1, ∃ w, w ∈ A u ∧ ‖w‖ < 1 := fun u hu => by
    obtain ⟨w, h1, h2⟩ := (hA u hu).2.2.2.1
    exact ⟨w, h1, mem_ball_zero_iff.1 h2⟩
  choose! w hw using hw
  obtain ⟨F, hF, hFc⟩ := (isCompact_sphere (0 : ℂ) 1).elim_nhds_subcover (fun u => ball u r) fun u _ => ball_mem_nhds u hr0
  obtain ⟨ρ, h1, h2, h3, h4⟩ : ∃ ρ : ℝ, (∀ u ∈ F, ‖w u‖ < ρ) ∧ 0 < ρ ∧ ρ < 1 ∧ 1 - ρ ^ 2 < ε ^ 2 := by
    have e1 : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∀ u ∈ F, ‖w u‖ < ρ := (F.eventually_all (l := 𝓝[<] (1 : ℝ))).2 fun u hu =>
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hw u (hF u hu)).2)
    have e2 : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), 0 < ρ := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds one_pos)
    have e3 : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ρ < 1 := self_mem_nhdsWithin
    have e4 : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), 1 - ρ ^ 2 < ε ^ 2 := by
      refine mem_nhdsWithin_of_mem_nhds ?_
      have : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝 1) (𝓝 (1 - 1 ^ 2)) := (by fun_prop : Continuous fun ρ : ℝ => 1 - ρ ^ 2).tendsto 1
      exact this.eventually (gt_mem_nhds (by simpa using pow_pos hε 2))
    exact (e1.and (e2.and (e3.and e4))).exists
  refine ⟨ρ, h2, h3, F.sup k + 1, fun V hV hVp hVρ hVT p hp q hq => ?_⟩
  by_contra hd
  have hpq := not_lt.1 hd
  have hne : p ≠ q := fun e => by rw [e, dist_self] at hpq; linarith
  have hn : ∀ v ∈ V, ‖v‖ < 1 := fun v hv => mem_ball_zero_iff.1 (hV hv)
  obtain ⟨n, hn1, hn2, hn3⟩ := side_ends hε (hn p hp).le (hn q hq).le hpq
  have hJ := hVp.joinedIn p hp q hq
  -- a set near each of the two ends
  have near : ∀ v : ℂ, ‖v‖ = 1 → ∃ u ∈ F, A u ⊆ ball v (2 * r) := fun v hv => by
    obtain ⟨u, hu, hvu⟩ := mem_iUnion₂.1 (hFc (mem_sphere_zero_iff_norm.2 hv))
    refine ⟨u, hu, fun z hz => ?_⟩
    have k1 : dist z u < r := (hA u (hF u hu)).2.2.1 hz
    have k2 : dist v u < r := hvu
    have := dist_triangle_right z v u
    rw [mem_ball]; linarith
  have hoff : ∀ u ∈ F, Disjoint (A u) V := fun u hu =>
    ((hVT (k u) (Nat.lt_succ_of_le (Finset.le_sup (f := k) hu))).mono_right (hA u (hF u hu)).1).symm
  obtain ⟨u, hu, hu'⟩ := near n hn1
  obtain ⟨v, hv, hv'⟩ := near (-n) (by rw [norm_neg, hn1])
  have hlc : Continuous (side p q) := by unfold side; fun_prop
  have hdp : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  refine no_pass h2 h3 hε h4 hpq (Γ := range hJ.somePath) (isCompact_range hJ.somePath.continuous)
    (isPreconnected_range hJ.somePath.continuous) ⟨0, hJ.somePath.source⟩ ⟨1, hJ.somePath.target⟩ ?_ hlc ?_ ?_
    (hA u (hF u hu)).2.1 (hA v (hF v hv)).2.1
    ⟨w u, (hw u (hF u hu)).1, mem_ball_zero_iff.2 (h1 u hu)⟩ ⟨w v, (hw v (hF v hv)).1, mem_ball_zero_iff.2 (h1 v hv)⟩
    (hA u (hF u hu)).2.2.2.2 (hA v (hF v hv)).2.2.2.2 (fun z hz => ?_) (fun z hz => ?_)
    ((hoff u hu).mono_right ?_) ((hoff v hv).mono_right ?_)
  · rintro _ ⟨s, rfl⟩
    have := hJ.somePath_mem s
    refine ⟨?_, hn _ this⟩
    by_contra h
    exact disjoint_left.1 hVρ this (mem_closedBall_zero_iff.2 (not_le.1 h).le)
  · intro z hz
    unfold side at hz
    have h0 : (z.im - p.im) * (q - p).re - (z.re - p.re) * (q - p).im = 0 := by
      rcases div_eq_zero_iff.1 hz with h | h
      · exact h
      · exact absurd h hdp.ne'
    have hsq : (q - p).re ^ 2 + (q - p).im ^ 2 ≠ 0 := by
      have : ‖q - p‖ ^ 2 = (q - p).re ^ 2 + (q - p).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [← this]; positivity
    refine ⟨((z.re - p.re) * (q - p).re + (z.im - p.im) * (q - p).im) / ((q - p).re ^ 2 + (q - p).im ^ 2), ?_⟩
    apply Complex.ext
    · rw [Complex.add_re, Complex.re_ofReal_mul, div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff hsq]
      linear_combination (-(q - p).im) * h0
    · rw [Complex.add_im, Complex.im_ofReal_mul, div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff hsq]
      linear_combination (q - p).re * h0
  · intro s
    unfold side
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul]
    rw [div_eq_zero_iff]; left; ring
  · have k1 := abs_le.1 (side_lip hne z n)
    have k2 : dist z n < 2 * r := hu' hz
    have : 2 * r < ε ^ 2 / 8 := by rw [hr]; nlinarith [pow_pos hε 2]
    linarith
  · have k1 := abs_le.1 (side_lip hne z (-n))
    have k2 : dist z (-n) < 2 * r := hv' hz
    have : 2 * r < ε ^ 2 / 8 := by rw [hr]; nlinarith [pow_pos hε 2]
    linarith
  · rintro _ ⟨s, rfl⟩; exact hJ.somePath_mem s
  · rintro _ ⟨s, rfl⟩; exact hJ.somePath_mem s

end CriticalFK.P212
