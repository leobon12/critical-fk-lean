import CriticalFK.P229Match
import CriticalFK.P229Clock

/-! P2274, part 3 (deterministic): **the clock and the sides are read from the jumps.** v, w are two paths, Θ an increasing change of time. If all jumps of w up to Θ T are those of v divided by t,
then Θ T = T / t (`clock_div`), and each side changes by 1/t times as much (`side_div`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2274
open S07 S11 P229

variable {v w : CornerPath} {T : ℝ≥0} {t : ℝ} {Θ : ℝ≥0 ≃o ℝ≥0}

theorem order_zero (Θ : ℝ≥0 ≃o ℝ≥0) : Θ 0 = 0 := by
  have := Θ.map_bot
  exact this

theorem div_right (ht : 0 < t) : Tendsto (fun ε : ℝ => ε / t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun ε : ℝ => ε / t) (𝓝 0) (𝓝 (0 / t)) := tendsto_id.div_const t
    rw [zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε using div_pos hε ht

/-- The window (0,T] goes onto the window (0,Θ T]. -/
theorem window_image (Θ : ℝ≥0 ≃o ℝ≥0) (T : ℝ≥0) (P P' : ℝ≥0 → Prop) (h : ∀ u, 0 < u → u ≤ T → (P' (Θ u) ↔ P u)) :
    {u | u ∈ Ioc 0 (Θ T) ∧ P' u} = Θ '' {u | u ∈ Ioc 0 T ∧ P u} := by
  ext u
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨x, rfl⟩ := Θ.surjective u
    have x1 : 0 < x := by rw [← order_zero Θ] at h1; exact Θ.lt_iff_lt.1 h1
    have x2 : x ≤ T := Θ.le_iff_le.1 h2
    exact ⟨x, ⟨⟨x1, x2⟩, (h x x1 x2).1 h3⟩, rfl⟩
  · rintro ⟨x, ⟨⟨x1, x2⟩, h3⟩, rfl⟩
    refine ⟨⟨?_, Θ.le_iff_le.2 x2⟩, (h x x1 x2).2 h3⟩
    rw [← order_zero Θ]; exact Θ.lt_iff_lt.2 x1

theorem count_lim {a : Side} (h : UniformClock v T) : Tendsto (fun ε : ℝ => 2 * ε * positiveJumpCount v a 0 T ε ∅) (𝓝[>] 0) (𝓝 (T : ℝ)) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨δ, hδ, hd⟩ := h ∅ η hη
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have := (hd ε hε 0 ⟨le_rfl, zero_le⟩ T ⟨zero_le, le_rfl⟩).1 a
  rw [Real.dist_eq]
  simpa using this

theorem clock_div (ht : 0 < t) (hv : UniformClock v T) (hw : UniformClock w (Θ T)) (hT : (T : ℝ≥0∞) < v.1) (hT' : (Θ T : ℝ≥0∞) < w.1) (h : ∀ u, 0 < u → u ≤ T → sideJump w .left (Θ u) = sideJump v .left u / t) : (Θ T : ℝ) = T / t := by
  have c1 := (count_lim (a := .left) hv).div_const t
  have c2 := (count_lim (a := .left) hw).comp (div_right ht)
  refine tendsto_nhds_unique (c2.congr' ?_) c1
  filter_upwards with ε
  have e : positiveJumpCount w .left 0 (Θ T) (ε / t) ∅ = positiveJumpCount v .left 0 T ε ∅ := by
    unfold positiveJumpCount
    have := window_image Θ T (fun u => (u : ℝ≥0∞) < v.1 ∧ ε < sideJump v .left u ∧ (u, Side.left) ∉ (∅ : Finset (ℝ≥0 × Side)))
      (fun u => (u : ℝ≥0∞) < w.1 ∧ ε / t < sideJump w .left u ∧ (u, Side.left) ∉ (∅ : Finset (ℝ≥0 × Side))) fun u h1 h2 => by
        have l1 : (u : ℝ≥0∞) < v.1 := lt_of_le_of_lt (by exact_mod_cast h2) hT
        have l2 : (Θ u : ℝ≥0∞) < w.1 := lt_of_le_of_lt (by exact_mod_cast Θ.le_iff_le.2 h2) hT'
        rw [h u h1 h2, div_lt_div_iff_of_pos_right ht]; simp [l1, l2]
    rw [this, ncard_image_of_injective _ Θ.injective]
  show 2 * (ε / t) * (positiveJumpCount w .left 0 (Θ T) (ε / t) ∅ : ℝ) = _
  rw [e]; ring

theorem side_div (ht : 0 < t) (hv : PathRecovery v) (hw : PathRecovery w) (hT : (T : ℝ≥0∞) < v.1) (hT' : (Θ T : ℝ≥0∞) < w.1) (a : Side)
    (h : ∀ u, 0 < u → u ≤ T → sideJump w a (Θ u) = sideJump v a u / t) : sidePath w a (Θ T) - sidePath w a 0 = (sidePath v a T - sidePath v a 0) / t := by
  have c1 := (increment_limit hv a (zero_le : 0 ≤ T) hT ∅).div_const t
  have c2 := (increment_limit hw a (zero_le : 0 ≤ Θ T) hT' ∅).comp (div_right ht)
  have e0 : ∀ (v : CornerPath) (T : ℝ≥0), localIncrement v a 0 T ∅ = sidePath v a T - sidePath v a 0 := fun v T => by simp [localIncrement]
  rw [e0] at c1 c2
  refine tendsto_nhds_unique (c2.congr' ?_) c1
  filter_upwards with ε
  have e : keep w a 0 (Θ T) ∅ (ε / t) = Θ '' keep v a 0 T ∅ ε :=
    window_image Θ T (fun u => ε < |sideJump v a u| ∧ (u, a) ∉ (∅ : Finset (ℝ≥0 × Side))) (fun u => ε / t < |sideJump w a u| ∧ (u, a) ∉ (∅ : Finset (ℝ≥0 × Side))) fun u h1 h2 => by
      rw [h u h1 h2, abs_div, abs_of_pos ht, div_lt_div_iff_of_pos_right ht]; simp
  show ∑ᶠ u ∈ keep w a 0 (Θ T) ∅ (ε / t), sideJump w a u = _
  rw [e, finsum_mem_image Θ.injective.injOn, div_eq_inv_mul, ← smul_eq_mul, smul_finsum]
  refine finsum_congr fun u => ?_
  rw [smul_finsum]
  refine finsum_congr fun hu => ?_
  rw [h u hu.1.1 hu.1.2, smul_eq_mul, div_eq_inv_mul]

end CriticalFK.P2274
#print axioms CriticalFK.P2274.clock_div
#print axioms CriticalFK.P2274.side_div
