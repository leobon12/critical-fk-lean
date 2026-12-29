import CriticalFK.P484Area
import CriticalFK.P1335Tree

/-! P1782: sizes at the scale `P`: logarithms, the unit of volume, the disk weights. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1782

/-- All what is needed about a large scale. -/
structure Big (δ P : ℝ) : Prop where
  one : 1 < P
  low : 2 ≤ δ * P / 2
  logs : ∀ x : ℝ, δ * P / 2 ≤ x → x ≤ 3 * P / δ → Real.log P / 2 ≤ Real.log x ∧ Real.log x ≤ 2 * Real.log P

theorem big {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ P : ℝ in atTop, Big δ P := by
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop (4 / δ), eventually_ge_atTop (4 / δ ^ 2), eventually_ge_atTop (3 / δ)]
    with P h1 h2 h3 h4
  have h0 : 0 < P := by linarith
  rw [div_le_iff₀ hδ] at h2
  rw [div_le_iff₀ (by positivity)] at h3
  refine ⟨h1, by linarith, fun x hx hx' => ?_⟩
  have hx0 : 0 < x := by nlinarith
  constructor
  · have h5 : P ≤ x ^ 2 := by
      calc P ≤ (δ * P / 2) ^ 2 := by nlinarith
        _ ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
    have h6 := Real.log_le_log h0 h5
    rw [Real.log_pow] at h6; push_cast at h6; linarith
  · have h5 : x ≤ P ^ 2 := by
      calc x ≤ 3 / δ * P := by rw [div_mul_eq_mul_div]; exact hx'
        _ ≤ P * P := by gcongr
        _ = P ^ 2 := by ring
    have h6 := Real.log_le_log hx0 h5
    rw [Real.log_pow] at h6; push_cast at h6; exact h6

variable {δ P : ℝ}

theorem Big.log_pos (h : Big δ P) : 0 < Real.log P := Real.log_pos h.one

theorem three (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : Big δ P) : 2 * P / δ + 1 ≤ 3 * P / δ := by
  have : 1 ≤ P / δ := by rw [le_div_iff₀ hδ]; linarith [h.one]
  have e1 : 2 * P / δ = 2 * (P / δ) := by ring
  have e2 : 3 * P / δ = 3 * (P / δ) := by ring
  rw [e1, e2]; linarith

/-- The unit `v l` against the unit of volume at the scale `P`. -/
theorem v_bounds (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : Big δ P) {l : ℕ} (h1 : δ * P / 2 ≤ l) (h2 : (l : ℝ) ≤ 2 * P / δ) :
    δ ^ 2 / 16 ≤ S03.v l * P1335.unit P ∧ S03.v l * P1335.unit P ≤ 16 / δ ^ 2 := by
  have hP : 0 < P := by linarith [h.one]
  have hL := h.log_pos
  have hl : (0 : ℝ) < l := by linarith [h.low]
  obtain ⟨h3, h4⟩ := h.logs l h1 (by linarith [three hδ hδ1 h])
  unfold S03.v P1335.unit
  rw [div_mul_div_comm]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    calc δ ^ 2 / 16 * ((l : ℝ) ^ 2 * Real.log P ^ 2) ≤ δ ^ 2 / 16 * ((2 * P / δ) ^ 2 * Real.log P ^ 2) := by gcongr
      _ = (Real.log P / 2) ^ 2 * P ^ 2 := by field_simp; ring
      _ ≤ _ := by gcongr
  · rw [div_le_iff₀ (by positivity)]
    calc Real.log l ^ 2 * P ^ 2 ≤ (2 * Real.log P) ^ 2 * P ^ 2 := by gcongr
      _ = 16 / δ ^ 2 * ((δ * P / 2) ^ 2 * Real.log P ^ 2) := by field_simp; ring
      _ ≤ _ := by gcongr

/-- The common size of `f l / (k+l)`. -/
def size (P : ℝ) : ℝ := Real.log P / P ^ 3

theorem Big.size_pos (h : Big δ P) : 0 < size P := by
  have := h.log_pos; have := h.one; unfold size; positivity

theorem weight_upper (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, Big δ P → ∀ k l : ℕ, δ * P ≤ k → δ * P ≤ l →
    (l : ℝ) ≤ P / δ → S03.f l / (k + l : ℕ) ≤ C * size P := by
  obtain ⟨_, C₂, _, hC, hf⟩ := P484.disk_bounds.2.2.1
  refine ⟨C₂ * 2 / δ ^ 3, by positivity, fun P h k l hk hl hl' => ?_⟩
  have hP : 0 < P := by linarith [h.one]
  have hL := h.log_pos
  have hd : 0 < δ * P := by positivity
  have h2 : (l : ℝ) + 2 ≤ 3 * P / δ := by
    have h3 : 1 ≤ P / δ := by rw [le_div_iff₀ hδ]; linarith [h.one]
    have e2 : 3 * P / δ = 3 * (P / δ) := by ring
    have h5 : 2 ≤ 2 * (P / δ) := by linarith
    rw [e2]; linarith
  have h3 := (h.logs (l + 2) (by linarith) h2).2
  calc S03.f l / (k + l : ℕ) ≤ (C₂ * (2 * Real.log P) / (δ * P) ^ 2) / (δ * P) := by
        refine div_le_div₀ (by positivity) ((hf l).2.trans ?_) hd (by push_cast; linarith)
        refine div_le_div₀ (by positivity) (by gcongr) (by positivity) ?_
        exact pow_le_pow_left₀ hd.le (by linarith) 2
    _ = _ := by unfold size; field_simp

theorem weight_lower (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ c : ℝ, 0 < c ∧ ∀ P : ℝ, Big δ P → ∀ k l : ℕ, (k : ℝ) ≤ P / δ →
    δ * P / 2 ≤ l → (l : ℝ) ≤ 2 * P / δ → c * size P ≤ S03.f l / (k + l : ℕ) := by
  obtain ⟨C₁, _, hC, _, hf⟩ := P484.disk_bounds.2.2.1
  refine ⟨C₁ * δ ^ 3 / 54, by positivity, fun P h k l hk hl hl' => ?_⟩
  have hP : 0 < P := by linarith [h.one]
  have hL := h.log_pos
  have hl0 : (0 : ℝ) < l := by linarith [h.low]
  have h2 := three hδ hδ1 h
  have h3 := (h.logs l hl (by linarith)).1
  have h4 : Real.log l ≤ Real.log (l + 2) := Real.log_le_log hl0 (by linarith)
  have hs : ((k + l : ℕ) : ℝ) ≤ 3 * P / δ := by
    push_cast
    have e1 : 2 * P / δ = 2 * (P / δ) := by ring
    have e2 : 3 * P / δ = 3 * (P / δ) := by ring
    rw [e1] at hl'; rw [e2]; linarith
  calc C₁ * δ ^ 3 / 54 * size P = (C₁ * (Real.log P / 2) / (3 * P / δ) ^ 2) / (3 * P / δ) := by unfold size; field_simp; norm_num
    _ ≤ _ := by
        have h0 : C₁ * (Real.log P / 2) / (3 * P / δ) ^ 2 ≤ S03.f l := by
          refine le_trans ?_ (hf l).1
          refine div_le_div₀ (mul_nonneg hC.le (by linarith)) (by gcongr; linarith) (by positivity) ?_
          exact pow_le_pow_left₀ (by positivity) (by linarith) 2
        refine div_le_div₀ (le_trans (by positivity) h0) h0 (by push_cast; positivity) hs

end CriticalFK.P1782
