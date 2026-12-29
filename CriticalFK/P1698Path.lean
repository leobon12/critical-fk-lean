import CriticalFK.P661J1

/-! P1698: `S48.PathNearLate` is stable when the limit path is changed a little in J1. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1698
open S48 S08 F14 P661

/-- `x` and `y` agree up to `η` after a change of time, on `[0, H]` in the time of `x`. -/
def Close (η : ℝ) (H : ℝ≥0) (x y : S07.CornerPath) : Prop :=
  ∃ m : ℝ≥0 ≃o ℝ≥0, (∀ t, |(m t : ℝ) - t| ≤ η) ∧ ∀ t ≤ H, |(y.2.val (m t)).1 - (x.2.val t).1| ≤ η ∧ |(y.2.val (m t)).2 - (x.2.val t).2| ≤ η

/-- The path of a corner in the space of side paths. -/
abbrev pathOf (v : S07.CornerPath) : S12.SidePath := limPath v 1

theorem pathOf_apply (v : S07.CornerPath) (t : ℝ≥0) : pathOf v t = WithLp.toLp 2 ![(v.2.val t).1, (v.2.val t).2] := by
  change WithLp.toLp 2 ![1 * (v.2.val (Real.toNNReal 1⁻¹ * t)).1, 1 * (v.2.val (Real.toNNReal 1⁻¹ * t)).2] = _
  simp

theorem close_of_tendsto {ι : Type*} {l : Filter ι} {z : ι → S07.CornerPath} {v : S07.CornerPath} (h : Tendsto (fun i => pathOf (z i)) l (𝓝 (pathOf v)))
    {η : ℝ} (hη : 0 < η) (H : ℝ≥0) : ∀ᶠ i in l, Close η H v (z i) := by
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 h η hη H] with i ⟨m, h1, h2⟩
  refine ⟨m, h1, fun t ht => ?_⟩
  have h3 := h2 t ht
  rw [pathOf_apply, pathOf_apply, dist_eq_norm] at h3
  have h4 := fun a : Fin 2 => (PiLp.norm_apply_le (WithLp.toLp 2 ![((z i).2.val (m t)).1, ((z i).2.val (m t)).2] - WithLp.toLp 2 ![(v.2.val t).1, (v.2.val t).2] :
    EuclideanSpace ℝ (Fin 2)) a).trans h3
  exact ⟨h4 0, h4 1⟩

/-- **Stability of the path clause.** -/
theorem path_stable {v₀ : S07.CornerPath} (h₀ : S07.CornerRegular v₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ (η : ℝ) (H : ℝ≥0), 0 < η ∧ ∀ v v' : S07.CornerPath, Close η H v₀ v → Close η H v₀ v' →
      |v.1.toReal - v₀.1.toReal| < η → |v'.1.toReal - v₀.1.toReal| < η → v'.1 < ⊤ →
      ∀ (k : ℕ) b w, 1 / δ ≤ (k : ℝ) → S48.PathNearLate δ k b w v → S48.PathNearLate ε k b w v' := by
  obtain ⟨δ₀, hδ₀, hend⟩ := end_small h₀ (η := ε / 16) (by positivity)
  set τ₀ := v₀.1.toReal with hτ₀
  have hτ : 0 < τ₀ := ENNReal.toReal_pos h₀.1.ne' h₀.2.1.ne
  obtain ⟨γ, hγ, g1, g2, g3⟩ : ∃ γ > 0, γ < δ₀ ∧ γ ≤ ε / 2 ∧ γ < τ₀ :=
    ⟨min δ₀ (min ε τ₀) / 2, by positivity, by have := min_le_left δ₀ (min ε τ₀); linarith,
      by have := (min_le_right δ₀ (min ε τ₀)).trans (min_le_left _ _); linarith, by have := (min_le_right δ₀ (min ε τ₀)).trans (min_le_right _ _); linarith⟩
  obtain ⟨η, hη, e1, e2, e3⟩ : ∃ η > 0, η ≤ 1 / 2 ∧ η ≤ ε / 16 ∧ η ≤ γ / 8 :=
    ⟨min (1 / 2) (min (ε / 16) (γ / 8)), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  let g : ℝ≥0 := ⟨τ₀ - γ, by linarith⟩
  let H : ℝ≥0 := ⟨τ₀ + 2, by linarith⟩
  have hgr : (g : ℝ) = τ₀ - γ := rfl
  have hHr : (H : ℝ) = τ₀ + 2 := rfl
  refine ⟨η, hη, η, H, hη, fun v v' ⟨m₁, a1, a2⟩ ⟨m₂, b1, b2⟩ hv hv' hfin k b w hk hN => ?_⟩
  obtain ⟨⟨h, c1, c2, c3, l, c4, c5⟩, c6⟩ := hN
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hk2 : 2 / (k : ℝ) ≤ 2 * η := by
    rw [div_le_iff₀ hk0]
    have := (div_le_iff₀ hη).1 hk
    linarith
  have hvt : v.1 < ⊤ := by
    by_contra ht
    have h1 : v.1 = ⊤ := not_lt_top_iff.1 ht
    rw [h1, ENNReal.toReal_top, zero_sub, abs_neg, abs_of_pos hτ] at hv
    linarith
  have hhτ : (h : ℝ) < v.1.toReal := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hvt.ne).2 c1
  obtain ⟨d1, d2⟩ := abs_lt.1 hv
  obtain ⟨d3, d4⟩ := abs_lt.1 hv'
  have hgH : g ≤ H := by rw [← NNReal.coe_le_coe, hgr, hHr]; linarith
  obtain ⟨f1, f2⟩ := abs_le.1 (a1 g)
  obtain ⟨f3, f4⟩ := abs_le.1 (b1 g)
  have hth : m₁ g ≤ h := by rw [← NNReal.coe_le_coe]; linarith
  -- behind `g` everything is small
  have small : ∀ s : ℝ≥0, g ≤ s → |(v₀.2.val s).1| ≤ ε / 16 ∧ |(v₀.2.val s).2| ≤ ε / 16 := fun s hs => hend s (by
    have := NNReal.coe_le_coe.2 hs; linarith)
  refine ⟨⟨m₂ g, ?_, by linarith, ?_, m₂.symm.trans (m₁.trans l), fun t ht => ?_, fun i c hi hc => ?_⟩, ?_⟩
  · refine (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hfin.ne).1 ?_
    change (m₂ g : ℝ) < _
    linarith
  · obtain ⟨p1, p2⟩ := b2 g hgH
    obtain ⟨p3, p4⟩ := small g le_rfl
    rw [abs_le] at p1 p2 p3 p4
    unfold S07.perimeter
    linarith [p1.2, p2.2, p3.2, p4.2]
  · obtain ⟨s, rfl⟩ := m₂.surjective t
    have hs : s ≤ g := m₂.le_iff_le.1 ht
    have e4 : (m₂.symm.trans (m₁.trans l)) (m₂ s) = l (m₁ s) := by simp
    rw [e4]
    obtain ⟨p1, p2⟩ := c4 (m₁ s) ((m₁.monotone hs).trans hth)
    obtain ⟨q1, q2⟩ := a2 s (hs.trans hgH)
    obtain ⟨q3, q4⟩ := b2 s (hs.trans hgH)
    have q5 := a1 s
    have q6 := b1 s
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at p2
    obtain ⟨p2, p3⟩ := p2
    rw [abs_lt] at p1 p2 p3
    rw [abs_le] at q1 q2 q3 q4 q5 q6
    refine ⟨abs_lt.2 ⟨by linarith [p1.1, q5.1, q6.2], by linarith [p1.2, q5.2, q6.1]⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨abs_lt.2 ⟨by linarith [p2.1, q1.1, q3.2], by linarith [p2.2, q1.2, q3.1]⟩,
      abs_lt.2 ⟨by linarith [p3.1, q2.1, q4.2], by linarith [p3.2, q2.2, q4.1]⟩⟩
  · have e4 : (m₂.symm.trans (m₁.trans l)) (m₂ g) = l (m₁ g) := by simp
    rw [e4] at hi
    by_cases h1 : (l h : ℝ) * F05.peelingTime k ≤ i
    · exact (c5 i c h1 hc).trans_le (mul_le_mul_of_nonneg_right (by linarith) hk0.le)
    · have hk1 : (1 : ℝ) < k := lt_of_lt_of_le (by rw [lt_div_iff₀ hη]; linarith) hk
      have hT := P163.clock_pos hk1
      have hme : (P163.clockMesh k : ℝ) = 1 / F05.peelingTime k := Real.coe_toNNReal _ (by positivity)
      have hme0 := P163.clockMesh_pos hk1
      let y : ℝ≥0 := i * P163.clockMesh k
      have hyr : (y : ℝ) = i / F05.peelingTime k := by
        change ((i * P163.clockMesh k : ℝ≥0) : ℝ) = _
        rw [NNReal.coe_mul, hme]; simp [div_eq_mul_inv]
      have hfl : ⌊y / P163.clockMesh k⌋₊ = i := by
        rw [mul_div_cancel_right₀ _ hme0.ne', Nat.floor_natCast]
      obtain ⟨t, ht⟩ := l.surjective y
      have h2 : m₁ g ≤ t := l.le_iff_le.1 (by rw [ht, ← NNReal.coe_le_coe, hyr, le_div_iff₀ hT]; exact hi)
      have h3 : t ≤ h := l.le_iff_le.1 (by rw [ht, ← NNReal.coe_le_coe, hyr, div_le_iff₀ hT]; exact (not_le.1 h1).le)
      have h4 := (c4 t h3).2
      rw [ht] at h4
      have h5 := P488.sum_word hk1 (t := y) (s := t) (by rw [hfl]; exact hc) h4
      obtain ⟨s, rfl⟩ := m₁.surjective t
      have h6 : g ≤ s := m₁.le_iff_le.1 h2
      have h7 : s ≤ H := by
        rw [← NNReal.coe_le_coe, hHr]
        have := NNReal.coe_le_coe.2 h3
        have := (abs_le.1 (a1 s)).1
        linarith
      obtain ⟨p1, p2⟩ := a2 s h7
      obtain ⟨p3, p4⟩ := small s h6
      rw [abs_le] at p1 p2 p3 p4 h5
      unfold S07.perimeter at h5
      rw [← div_lt_iff₀ hk0]
      linarith [p1.2, p2.2, p3.2, p4.2, h5.2]
  · rw [abs_lt] at c6 ⊢
    constructor <;> linarith [c6.1, c6.2]

end CriticalFK.P1698
