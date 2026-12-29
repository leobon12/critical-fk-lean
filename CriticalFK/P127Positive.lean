import CriticalFK.P127Tangent
import CriticalFK.S06DefsGeometry

/-! P127, deterministic part 4: with finite total width of the cheap cells in the four frames, every
macroscopic path in the disk has length bounded below. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical ComplexConjugate
namespace CriticalFK.P127
open CriticalFK.S06

/-- The abscissa moves by `8κ`: there is a time interval on which the point stays off the ends `±1`
and the abscissa moves by `κ`. -/
theorem exists_inner_move {f : ℝ → ℝ} (hf : Continuous f) {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 4) {s t : ℝ}
    (hst : s ≤ t) (hs : |f s| ≤ 1) (ht : |f t| ≤ 1) (h : 8 * κ ≤ |f s - f t|) :
    ∃ t0 t1, s ≤ t0 ∧ t0 ≤ t1 ∧ t1 ≤ t ∧ κ ≤ |f t0 - f t1| ∧ ∀ u ∈ Icc t0 t1, |f u| ≤ 1 - 2 * κ := by
  have key : ∀ A B : ℝ, |A| ≤ 1 → |B| ≤ 1 → 8 * κ ≤ B - A → ∃ a b, A ≤ a ∧ b ≤ B ∧ κ ≤ b - a ∧
      -(1 - 2 * κ) ≤ a ∧ b ≤ 1 - 2 * κ := fun A B hA hB hAB => by
    rw [abs_le] at hA hB
    refine ⟨max A (-(1 - 2 * κ)), min B (1 - 2 * κ), le_max_left _ _, min_le_left _ _, ?_, le_max_right _ _, min_le_right _ _⟩
    rcases max_cases A (-(1 - 2 * κ)) with h | h <;> rcases min_cases B (1 - 2 * κ) with h' | h' <;>
      rw [h.1, h'.1] <;> linarith
  rcases le_total (f s) (f t) with hle | hle
  · obtain ⟨a, b, k1, k2, k3, k4, k5⟩ := key _ _ hs ht (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at h)
    obtain ⟨t0, t1, a1, a2, a3, a4, a5, a6⟩ := traverse_up hf hst (by linarith : a ≤ b) k1 k2
    refine ⟨t0, t1, a1, a2, a3, ?_, fun u hu => abs_le.2 ⟨k4.trans (a6 u hu).1, (a6 u hu).2.trans k5⟩⟩
    rw [a4, a5, abs_sub_comm]; exact k3.trans (le_abs_self _)
  · obtain ⟨a, b, k1, k2, k3, k4, k5⟩ := key _ _ ht hs (by rwa [abs_of_nonneg (sub_nonneg.2 hle)] at h)
    obtain ⟨t0, t1, a1, a2, a3, a4, a5, a6⟩ := traverse_down hf hst (by linarith : a ≤ b) k2 k1
    refine ⟨t0, t1, a1, a2, a3, ?_, fun u hu => abs_le.2 ⟨k4.trans (a6 u hu).1, (a6 u hu).2.trans k5⟩⟩
    rw [a4, a5]; exact k3.trans (le_abs_self _)

/-- A continuous function without zeros keeps its sign. -/
theorem sign_const {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) (h : ∀ u ∈ Icc a b, g u ≠ 0) :
    (∀ u ∈ Icc a b, 0 < g u) ∨ ∀ u ∈ Icc a b, g u < 0 := by
  by_contra hc
  rw [not_or] at hc
  push Not at hc
  obtain ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩ := hc
  obtain ⟨w, hw, hw0⟩ := isPreconnected_Icc.intermediate_value hu hv hg.continuousOn ⟨hu', hv'⟩
  exact h w hw hw0

/-- Near the circle and off `±1` the height above the abscissa is small. -/
theorem collar {κ δ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 4) {z : ℂ} (hx : |z.re| ≤ 1 - 2 * κ) (hy : 0 < z.im)
    (hz : 1 - δ < ‖z‖) (hδ : δ ≤ 1) (hδ0 : 0 ≤ δ) : top z.re - z.im ≤ 2 * δ / κ := by
  have t1 := top_ge h0 h1 (x := z.re) (by linarith)
  have s1 := top_sq (x := z.re) (by linarith)
  have e : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hn : (1 - δ) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by linarith) hz.le 2
  have h3 : (top z.re - z.im) * (top z.re + z.im) = 1 - ‖z‖ ^ 2 := by linear_combination s1 + e
  have h2 : (top z.re - z.im) * (top z.re + z.im) ≤ 2 * δ := by rw [h3]; nlinarith [sq_nonneg δ]
  by_cases hneg : top z.re - z.im ≤ 0
  · exact hneg.trans (by positivity)
  · rw [le_div_iff₀ h0]
    exact (mul_le_mul_of_nonneg_left (by linarith) (not_le.1 hneg).le).trans h2

def frames : List ℂ := [1, -1, Complex.I, -Complex.I]

theorem norm_frames : ∀ χ ∈ frames, ‖χ‖ = 1 := by simp [frames]

theorem le_length {D : ℂ → ℂ → ℝ≥0∞} (hD : InteriorMetric (Metric.ball (0 : ℂ) 1) D) {ε κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1 / 4) (hκε : 32 * κ ≤ ε) (hT : ∀ χ ∈ frames, ∑' c, badw D χ κ c ≠ ⊤) :
    ∃ ℓ > 0, ∀ p : ℝ → ℂ, Continuous p → (∀ t ∈ Icc (0 : ℝ) 1, p t ∈ Metric.ball (0 : ℂ) 1) →
      ENNReal.ofReal ε ≤ Metric.ediam (p '' Icc 0 1) → ENNReal.ofReal ℓ ≤ length D p 0 1 := by
  have hs : ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1, D x y = D y x := hD.2.2.1
  have hex : ∀ χ, ∃ N : ℕ, χ ∈ frames → ∀ p : ℝ → ℂ, Continuous p → ∀ t0 t1 : ℝ, 0 ≤ t0 → t0 ≤ t1 → t1 ≤ 1 →
      (∀ t ∈ Icc t0 t1, p t ∈ Metric.ball (0 : ℂ) 1) →
      (∀ t ∈ Icc t0 t1, |(conj χ * p t).re| ≤ 1 - 2 * κ ∧ 0 < (conj χ * p t).im ∧
        top (conj χ * p t).re - (conj χ * p t).im ≤ dep κ N) →
      κ ≤ |(conj χ * p t0).re - (conj χ * p t1).re| → ENNReal.ofReal (κ / 40) ≤ length D p 0 1 := by
    intro χ
    by_cases h : χ ∈ frames
    · obtain ⟨N, hN⟩ := tangent hκ hκ1 (norm_frames χ h) hs (hT χ h)
      exact ⟨N, fun _ => hN⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose N hN using hex
  -- one depth for all frames
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ κ / 4 ∧ ∀ χ ∈ frames, 2 * δ / κ ≤ dep κ (N χ) := by
    have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (δ ≤ κ / 4) ∧ ∀ χ ∈ frames.toFinset, 2 * δ / κ ≤ dep κ (N χ) := by
      refine ((ge_mem_nhds (by positivity)).filter_mono nhdsWithin_le_nhds).and
        ((Filter.eventually_all_finset _).2 fun χ _ => ?_)
      have hc : Tendsto (fun δ : ℝ => 2 * δ / κ) (𝓝 0) (𝓝 (2 * 0 / κ)) := by
        have : Continuous fun δ : ℝ => 2 * δ / κ := by fun_prop
        exact this.tendsto 0
      rw [mul_zero, zero_div] at hc
      exact (hc.eventually (ge_mem_nhds (dep_pos hκ hκ1 (N χ)))).filter_mono nhdsWithin_le_nhds
    obtain ⟨δ, ⟨a, b⟩, c⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨δ, c, a, fun χ hχ => b χ (List.mem_toFinset.2 hχ)⟩
  -- the interior
  let K : Set (ℂ × ℂ) := (Metric.closedBall (0 : ℂ) (1 - δ) ×ˢ Metric.closedBall (0 : ℂ) 1) ∩ {x | dist x.1 x.2 = δ / 2}
  have hKc : IsCompact K := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_eq (continuous_fst.dist continuous_snd) continuous_const)
  have hKU : K ⊆ Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1 := fun x hx => by
    obtain ⟨⟨a, -⟩, b⟩ := hx
    have a' := mem_closedBall_zero_iff.1 a
    refine ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 ?_⟩
    have b' : dist x.1 x.2 = δ / 2 := b
    rw [dist_comm, dist_eq_norm] at b'
    calc ‖x.2‖ = ‖x.1 + (x.2 - x.1)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ < 1 := by linarith
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, ENNReal.ofReal m ≤ D x.1 x.2 := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact hx.elim⟩
    · obtain ⟨x, hx, hmin⟩ := hKc.exists_isMinOn h (hD.2.2.2.2.1.mono hKU)
      have hxU := hKU hx
      have h1 := hD.2.1 x.1 hxU.1 x.2 hxU.2
      have h2 : D x.1 x.2 ≠ 0 := fun h => by
        have e : x.1 = x.2 := h1.2.1 h
        have : dist x.1 x.2 = δ / 2 := hx.2
        rw [e, dist_self] at this; linarith
      refine ⟨(D x.1 x.2).toReal, ENNReal.toReal_pos h2 h1.1.ne, fun y hy => ?_⟩
      rw [ENNReal.ofReal_toReal h1.1.ne]; exact hmin hy
  refine ⟨min m (κ / 40), lt_min hm0 (by positivity), fun p hp hpU hdiam => ?_⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- two far points
  obtain ⟨s, hs01, t, ht01, hst, hfar⟩ : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, s ≤ t ∧ 16 * κ < dist (p s) (p t) := by
    by_contra hc
    push Not at hc
    have : Metric.ediam (p '' Icc 0 1) ≤ ENNReal.ofReal (16 * κ) := by
      refine Metric.ediam_le ?_
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_total s t with h | h
      · exact hc s hs t ht h
      · rw [dist_comm]; exact hc t ht s hs h
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hdiam.trans this)
    linarith
  by_cases hin : ∃ τ ∈ Icc (0 : ℝ) 1, ‖p τ‖ ≤ 1 - δ
  · -- the path leaves a small ball around an interior point
    obtain ⟨τ, hτ, hτn⟩ := hin
    refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
    obtain ⟨e, he, hed⟩ : ∃ e ∈ Icc (0 : ℝ) 1, δ / 2 ≤ dist (p τ) (p e) := by
      by_contra hc
      push Not at hc
      have := dist_triangle_left (p s) (p t) (p τ)
      linarith [hc s hs01, hc t ht01]
    obtain ⟨v, hv, hvd⟩ := intermediate_value_uIcc (f := fun u => dist (p τ) (p u)) (a := τ) (b := e)
      (continuous_const.dist hp).continuousOn (show δ / 2 ∈ uIcc _ _ by
        rw [dist_self, uIcc_of_le dist_nonneg]; exact ⟨by positivity, hed⟩)
    have hv01 : v ∈ Icc (0 : ℝ) 1 := (uIcc_subset_Icc hτ he) hv
    have hK : (p τ, p v) ∈ K := ⟨⟨mem_closedBall_zero_iff.2 hτn, Metric.ball_subset_closedBall (hpU v hv01)⟩, hvd⟩
    refine (hm _ hK).trans ?_
    rcases le_total τ v with h | h
    · exact two_le_length D p hτ.1 h hv01.2
    · show D (p τ) (p v) ≤ _
      rw [hs _ (hpU τ hτ) _ (hpU v hv01)]
      exact two_le_length D p hv01.1 h hτ.2
  · push Not at hin
    refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
    -- in a frame `ζ` with a moving abscissa
    have main : ∀ ζ : ℂ, ζ ∈ frames → -ζ ∈ frames → 8 * κ ≤ |(conj ζ * p s).re - (conj ζ * p t).re| →
        ENNReal.ofReal (κ / 40) ≤ length D p 0 1 := by
      intro ζ hζ hζ' hmv
      have nζ := norm_frames ζ hζ
      have nq : ∀ u, ‖conj ζ * p u‖ = ‖p u‖ := fun u => by rw [norm_mul, RCLike.norm_conj, nζ, one_mul]
      have cq : Continuous fun u => conj ζ * p u := continuous_const.mul hp
      have hle1 : ∀ u ∈ Icc (0 : ℝ) 1, |(conj ζ * p u).re| ≤ 1 := fun u hu =>
        (Complex.abs_re_le_norm _).trans (by rw [nq]; exact (mem_ball_zero_iff.1 (hpU u hu)).le)
      obtain ⟨t0, t1, a1, a2, a3, a4, a5⟩ := exists_inner_move (Complex.continuous_re.comp cq) hκ hκ1 hst
        (hle1 s hs01) (hle1 t ht01) hmv
      have hsub : ∀ u ∈ Icc t0 t1, u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨hs01.1.trans (a1.trans hu.1), hu.2.trans (a3.trans ht01.2)⟩
      have hne : ∀ u ∈ Icc t0 t1, (conj ζ * p u).im ≠ 0 := fun u hu h0 => by
        have h2 := hin u (hsub u hu)
        have h3 : ‖conj ζ * p u‖ ≤ 1 - 2 * κ := (Complex.norm_le_abs_re_add_abs_im _).trans (by
          rw [h0, abs_zero, add_zero]; exact a5 u hu)
        rw [nq] at h3; linarith
      rcases sign_const (Complex.continuous_im.comp cq) a2 hne with hpos | hneg
      · refine hN ζ hζ p hp t0 t1 (hs01.1.trans a1) a2 (a3.trans ht01.2) (fun u hu => hpU u (hsub u hu)) (fun u hu => ?_) a4
        refine ⟨a5 u hu, hpos u hu, (collar hκ hκ1 (a5 u hu) (hpos u hu) ?_ (by linarith) hδ0.le).trans (hδ ζ hζ)⟩
        rw [nq]; exact hin u (hsub u hu)
      · have hn : ∀ u, conj (-ζ) * p u = -(conj ζ * p u) := fun u => by rw [map_neg, neg_mul]
        refine hN (-ζ) hζ' p hp t0 t1 (hs01.1.trans a1) a2 (a3.trans ht01.2) (fun u hu => hpU u (hsub u hu)) (fun u hu => ?_) ?_
        · rw [hn]
          have b1 : |(-(conj ζ * p u)).re| ≤ 1 - 2 * κ := by rw [Complex.neg_re, abs_neg]; exact a5 u hu
          have b2 : 0 < (-(conj ζ * p u)).im := by rw [Complex.neg_im]; exact neg_pos.2 (hneg u hu)
          refine ⟨b1, b2, (collar hκ hκ1 b1 b2 ?_ (by linarith) hδ0.le).trans (hδ (-ζ) hζ')⟩
          rw [norm_neg, nq]; exact hin u (hsub u hu)
        · rw [hn, hn, Complex.neg_re, Complex.neg_re, ← abs_neg]
          refine le_trans a4 (le_of_eq ?_)
          simp only [Function.comp]; congr 1; ring
    have h16 : 16 * κ ≤ |(p s - p t).re| + |(p s - p t).im| := by
      rw [dist_eq_norm] at hfar; exact hfar.le.trans (Complex.norm_le_abs_re_add_abs_im _)
    rcases le_total (8 * κ) |(p s - p t).re| with h | h
    · refine main 1 (by simp [frames]) (by simp [frames]) ?_
      simpa using h
    · refine main Complex.I (by simp [frames]) (by simp [frames]) ?_
      have h2 : 8 * κ ≤ |(p s - p t).im| := by linarith
      simpa using h2

/-- The deterministic conclusion. -/
theorem lowerCost_pos {D : ℂ → ℂ → ℝ≥0∞} (hD : InteriorMetric (Metric.ball (0 : ℂ) 1) D)
    (hT : ∀ k : ℕ, ∀ χ ∈ frames, ∑' c, badw D χ (1 / ((k : ℝ) + 4)) c ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    0 < lowerCost (Metric.ball (0 : ℂ) 1) D ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (32 / ε)
  have hk0 : (0 : ℝ) < (k : ℝ) + 4 := by positivity
  obtain ⟨ℓ, h0, h⟩ := le_length hD (ε := ε) (κ := 1 / ((k : ℝ) + 4)) (by positivity)
    (by rw [div_le_div_iff₀ hk0 (by norm_num)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    (by rw [mul_one_div, div_le_iff₀ hk0]; rw [div_lt_iff₀ hε] at hk; nlinarith) (hT k)
  refine (ENNReal.ofReal_pos.2 h0).trans_le (le_iInf₂ fun p hp => ?_)
  exact h p.1 p.1.continuous p.2 hp

end CriticalFK.P127
