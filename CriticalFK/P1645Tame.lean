import CriticalFK.P1645Defs

/-! P1645: arithmetic of tame integer sequences, and reduction modulo a length. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1645
open P965

variable {P : ℕ → ℝ} {y y' z L : ℕ → ℤ}

theorem fixed_limit (hP : Tendsto P atTop atTop) (h : Fixed y) : Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 0) := by
  obtain ⟨d, h⟩ := h
  exact (tendsto_const_nhds (x := (d : ℝ)).div_atTop hP).congr' (h.mono fun j hj => by simp only [hj])

theorem Tame.limit (hP : Tendsto P atTop atTop) (h : Tame P y) : ∃ c : ℝ, Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 c) := by
  rcases h with h | ⟨c, -, h⟩
  · exact ⟨0, fixed_limit hP h⟩
  · exact ⟨c, h⟩

theorem Tame.fixed (h : Tame P y) (h0 : Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 0)) : Fixed y := by
  rcases h with h | ⟨c, hc, h⟩
  · exact h
  · exact absurd (tendsto_nhds_unique h h0) hc

theorem top_of (hP : Tendsto P atTop atTop) {c : ℝ} (hc : 0 < c) (h : Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 c)) :
    Tendsto (fun j => (y j : ℝ)) atTop atTop := by
  refine (h.pos_mul_atTop hc hP).congr' ?_
  filter_upwards [hP.eventually_gt_atTop 0] with j hj
  exact div_mul_cancel₀ _ hj.ne'

theorem Tame.sharp (hP : Tendsto P atTop atTop) (h : Tame P y) : Sharp y := by
  rcases h with h | ⟨c, hc, h⟩
  · exact .inl h
  rcases lt_or_gt_of_ne hc with h0 | h0
  · refine .inr (.inr ?_)
    have h1 := top_of (y := fun j => -y j) hP (neg_pos.2 h0) (h.neg.congr fun j => by push_cast; ring)
    have h2 := tendsto_neg_atTop_atBot.comp (tendsto_intCast_atTop_iff.1 h1)
    exact h2.congr fun j => by simp
  · exact .inr (.inl (tendsto_intCast_atTop_iff.1 (top_of hP h0 h)))

/-- **Reduction modulo a length** subtracts a fixed multiple of it, from some size on. -/
theorem emod_fixed (hP : Tendsto P atTop atTop) {l : ℝ} (hl : 0 < l) (hL : Tendsto (fun j => (L j : ℝ) / P j) atTop (𝓝 l))
    (h : ∀ q : ℤ, Tame P fun j => z j - q * L j) : ∃ q : ℤ, ∀ᶠ j in atTop, z j % L j = z j - q * L j := by
  have use : ∀ {j : ℕ} (q : ℤ), 0 ≤ z j - q * L j → z j - q * L j < L j → z j % L j = z j - q * L j := fun {j} q h1 h2 => by
    rw [← Int.emod_eq_of_lt h1 h2, Int.sub_mul_emod_self_right]
  obtain ⟨c, hc⟩ := (show Tame P z by simpa using h 0).limit hP
  have lim : ∀ q : ℤ, Tendsto (fun j => ((z j - q * L j : ℤ) : ℝ) / P j) atTop (𝓝 (c - q * l)) := fun q =>
    (hc.sub (hL.const_mul (q : ℝ))).congr fun j => by push_cast; ring
  have pos : ∀ {y : ℕ → ℤ} {d : ℝ}, 0 < d → Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 d) → ∀ᶠ j in atTop, 0 < y j := fun hd hy => by
    filter_upwards [(top_of hP hd hy).eventually_gt_atTop 0] with j hj
    exact_mod_cast hj
  set q := ⌊c / l⌋ with hq
  have h1 : (q : ℝ) * l ≤ c := (le_div_iff₀ hl).1 (Int.floor_le _)
  have h2 : c < (q + 1) * l := (div_lt_iff₀ hl).1 (Int.lt_floor_add_one _)
  rcases h1.lt_or_eq with h1 | h1
  · refine ⟨q, ?_⟩
    have h3 := pos (sub_pos.2 h1) (lim q)
    have h4 := pos (y := fun j => L j - (z j - q * L j)) (d := l - (c - q * l)) (by nlinarith)
      ((hL.sub (lim q)).congr fun j => by push_cast; ring)
    filter_upwards [h3, h4] with j h3 h4
    exact use q h3.le (by omega)
  · have h3 := lim q
    rw [h1, sub_self] at h3
    obtain ⟨d, hd⟩ := (h q).fixed h3
    have h4 := (tendsto_intCast_atTop_iff (R := ℝ).1 (top_of hP hl hL)).eventually_gt_atTop (|d|)
    rcases le_or_gt 0 d with h0 | h0
    · refine ⟨q, ?_⟩
      filter_upwards [hd, h4] with j h5 h6
      rw [abs_of_nonneg h0] at h6
      exact use q (by omega) (by omega)
    · refine ⟨q - 1, ?_⟩
      filter_upwards [hd, h4] with j h5 h6
      rw [abs_of_neg h0] at h6
      have h7 : z j - (q - 1) * L j = d + L j := by rw [← h5]; ring
      exact use (q - 1) (by omega) (by omega)

end CriticalFK.P1645
