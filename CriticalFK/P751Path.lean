import CriticalFK.P751Rise
import CriticalFK.P471Plan

/-! Deterministic part: which events cover the bad set of a regular corner path. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P751
open F04 S07

theorem coe_life {v : CornerPath} (hv : CornerRegular v) :
    (v.1.toNNReal : ℝ≥0∞) = v.1 := ENNReal.coe_toNNReal hv.2.1.ne

theorem norm_le_sum {v : CornerPath} (hv : CornerRegular v) (s : ℝ≥0) :
    ‖v.2.val s‖ ≤ (v.2.val s).1 + (v.2.val s).2 := by
  rcases lt_or_ge (s : ℝ≥0∞) v.1 with h | h
  · have hq := hv.2.2.2.1 s h
    have h1 : 0 < (v.2.val s).1 := hq.1
    have h2 : 0 < (v.2.val s).2 := hq.2
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h1, abs_of_pos h2]
    exact max_le (by linarith) (by linarith)
  · rw [hv.2.2.2.2.2.1 s h]; simp

theorem leftLim_dead {v : CornerPath} (hv : CornerRegular v) {r : ℝ≥0}
    (hr : v.1 ≤ (r : ℝ≥0∞)) : Function.leftLim v.2.val r = 0 := by
  have hT : 0 < v.1.toNNReal := ENNReal.toNNReal_pos hv.1.ne' hv.2.1.ne
  have hr' : v.1.toNNReal ≤ r := ENNReal.coe_le_coe.1 (by rwa [coe_life hv])
  have : (𝓝[<] r).NeBot := P143.leftNeBot (hT.trans_le hr')
  apply leftLim_eq_of_tendsto
  rcases hr'.eq_or_lt with rfl | h
  · exact squeeze_zero_norm (norm_le_sum hv) hv.2.2.1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT h] with s hs
    exact (hv.2.2.2.2.2.1 s (by rw [← coe_life hv]; exact ENNReal.coe_le_coe.2 hs.1.le)).symm

theorem coordinate_le (a : Side) (y : ℝ × ℝ) : coordinate a y ≤ ‖y‖ := by
  cases a
  · exact (le_abs_self _).trans (norm_fst_le y)
  · exact (le_abs_self _).trans (norm_snd_le y)

theorem bad_cover {v : CornerPath} (hv : CornerRegular v) {ε δ δ₁ δ₂ η : ℝ} {T : ℝ≥0}
    {τ : ℕ → ℝ≥0} {K : ℕ} (hη : 0 < η) (hηε : η < ε) (hδ : δ < δ₁) (hη₂ : 2 * η ≤ δ₂)
    (hτ : ∀ t ≤ T, ∃ k < K, t ≤ τ k ∧ (τ k : ℝ≥0∞) < t + ENNReal.ofReal ε)
    (hbad : v ∈ P471.cornerTailBad ε δ) :
    (T : ℝ≥0∞) < v.1 ∨ v ∈ rise T δ₁ η ∨ v ∈ rise T δ₂ (ε / 2) ∨
      ∃ k < K, ((τ k : ℝ≥0) : ℝ≥0∞) < v.1 ∧ ‖v.2.val (τ k)‖ ≤ η := by
  by_contra hno
  simp only [not_or, not_exists, not_and, not_lt, not_le] at hno
  obtain ⟨hT, h1, h2, h3⟩ := hno
  have hε : 0 < ε := hη.trans hηε
  have hlt {s : ℝ≥0} (hs : (s : ℝ≥0∞) < v.1) : s < T := ENNReal.coe_lt_coe.1 (hs.trans_le hT)
  obtain ⟨t, hmin, h⟩ := hbad
  rcases lt_or_ge (t : ℝ≥0∞) v.1 with ht | ht
  · have hsmall : ∀ r, t ≤ r → ‖v.2.val r‖ ≤ η := by
      intro r hr
      rcases lt_or_ge (r : ℝ≥0∞) v.1 with hrv | hrv
      · by_contra hbig
        exact h1 ⟨t, r, hr, hlt hrv, hrv,
          (min_le_iff.1 hmin).imp (·.trans_lt hδ) (·.trans_lt hδ), not_le.1 hbig⟩
      · rw [hv.2.2.2.2.2.1 r hrv, norm_zero]; exact hη.le
    rcases h with h | ⟨r, hr, h | h⟩
    · obtain ⟨k, hk, hk1, hk2⟩ := hτ t (hlt ht).le
      exact absurd (hsmall _ hk1) (not_le.2 (h3 k hk (hk2.trans h)))
    · exact absurd (hsmall r hr) (not_le.2 (hηε.trans h))
    · have hl := v.2.property.tendsto_nhdsLT_leftLim r
      rcases hr.lt_or_eq with htr | rfl
      · have : (𝓝[<] r).NeBot := P143.leftNeBot (zero_le.trans_lt htr)
        have : ‖Function.leftLim v.2.val r‖ ≤ η := by
          refine le_of_tendsto hl.norm ?_
          filter_upwards [Ioo_mem_nhdsLT htr] with s hs using hsmall s hs.1.le
        linarith
      · rcases eq_or_ne t 0 with rfl | h0
        · rw [leftLim_eq_of_eq_bot _ (show 𝓝[<] (0 : ℝ≥0) = ⊥ by simp)] at h
          exact absurd (hsmall 0 le_rfl) (not_le.2 (hηε.trans h))
        · have hne : (𝓝[<] t).NeBot := P143.leftNeBot (pos_iff_ne_zero.2 h0)
          have hside (a : Side) (ha : sideJump v a t = 0) : False := by
            have hsl : sideLeft v a t < δ₂ := by
              rw [← sub_eq_zero.1 ha]
              have := (coordinate_le a (v.2.val t)).trans (hsmall t le_rfl)
              change coordinate a (v.2.val t) < δ₂
              linarith
            have hs := (P142.cadlag_side v a).tendsto_nhdsLT_leftLim t
            obtain ⟨s, hs1, hs2, hs3⟩ := ((hs.eventually_lt_const hsl).and
              ((hl.norm.eventually_const_lt (show ε / 2 < _ by linarith)).and
                self_mem_nhdsWithin)).exists
            have hsv : (s : ℝ≥0∞) < v.1 := (ENNReal.coe_lt_coe.2 hs3).trans ht
            refine h2 ⟨s, s, le_rfl, hlt hsv, hsv, ?_, hs2⟩
            cases a
            · exact .inl hs1
            · exact .inr hs1
          exact (hv.2.2.2.2.2.2 t).elim (hside .left) (hside .right)
  · rcases h with h | ⟨r, hr, h⟩
    · exact absurd (h.trans_le ht) (not_lt.2 le_self_add)
    · have hrv : v.1 ≤ (r : ℝ≥0∞) := ht.trans (ENNReal.coe_le_coe.2 hr)
      rw [hv.2.2.2.2.2.1 r hrv, leftLim_dead hv hrv, norm_zero, or_self] at h
      exact absurd h (not_lt.2 hε.le)

end CriticalFK.P751
