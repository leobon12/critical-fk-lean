import CriticalFK.F06RectanglePieces

/-! # Common boundaries of adjacent and nested rectangles -/

namespace CriticalFK.F06

open Set Topology

theorem mem_rectPieces {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁)
    (l r b t : Bool) (z : ℂ) :
    z ∈ rectPieces x₀ x₁ y₀ y₁ l r b t ↔
      (l = true ∧ z.re = x₀ ∧ y₀ ≤ z.im ∧ z.im ≤ y₁) ∨
      (r = true ∧ z.re = x₁ ∧ y₀ ≤ z.im ∧ z.im ≤ y₁) ∨
      (b = true ∧ z.im = y₀ ∧ x₀ ≤ z.re ∧ z.re ≤ x₁) ∨
      (t = true ∧ z.im = y₁ ∧ x₀ ≤ z.re ∧ z.re ≤ x₁) := by
  cases l <;> cases r <;> cases b <;> cases t <;>
    simp [rectPieces,mem_vertical_segment hy,mem_horizontal_segment hx,or_assoc]

theorem nested_rectangle_frontiers {a b c d x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ < x₁) (hy : y₀ < y₁)
    (ha : a ≤ x₀) (hb : x₁ ≤ b) (hc : c ≤ y₀) (hd : y₁ ≤ d) :
    frontier (openRect x₀ x₁ y₀ y₁) ∩ frontier (openRect a b c d) =
      rectPieces x₀ x₁ y₀ y₁ (decide (x₀ = a)) (decide (x₁ = b))
        (decide (y₀ = c)) (decide (y₁ = d)) := by
  ext z
  rw [mem_inter_iff,mem_frontier_openRect hx hy,
    mem_frontier_openRect (by linarith : a < b) (by linarith : c < d),
    mem_rectPieces hx hy]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hxz,hyz,-⟩,⟨-, -, h | h | h | h⟩⟩
    · exact Or.inl ⟨by linarith [hxz.1],by linarith [hxz.1],hyz⟩
    · exact Or.inr (Or.inl ⟨by linarith [hxz.2],by linarith [hxz.2],hyz⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith [hyz.1],by linarith [hyz.1],hxz⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by linarith [hyz.2],by linarith [hyz.2],hxz⟩))
  · rintro (⟨he,hz,hyz⟩ | ⟨he,hz,hyz⟩ | ⟨he,hz,hxz⟩ | ⟨he,hz,hxz⟩)
    · exact ⟨⟨by rw [hz]; exact ⟨le_rfl,hx.le⟩,hyz,Or.inl hz⟩,
        ⟨by constructor <;> linarith,⟨hc.trans hyz.1,hyz.2.trans hd⟩,Or.inl (hz.trans he)⟩⟩
    · exact ⟨⟨by rw [hz]; exact ⟨hx.le,le_rfl⟩,hyz,Or.inr (Or.inl hz)⟩,
        ⟨by constructor <;> linarith,⟨hc.trans hyz.1,hyz.2.trans hd⟩,
          Or.inr (Or.inl (hz.trans he))⟩⟩
    · exact ⟨⟨hxz,by rw [hz]; exact ⟨le_rfl,hy.le⟩,Or.inr (Or.inr (Or.inl hz))⟩,
        ⟨⟨ha.trans hxz.1,hxz.2.trans hb⟩,by constructor <;> linarith,
          Or.inr (Or.inr (Or.inl (hz.trans he)))⟩⟩
    · exact ⟨⟨hxz,by rw [hz]; exact ⟨hy.le,le_rfl⟩,Or.inr (Or.inr (Or.inr hz))⟩,
        ⟨⟨ha.trans hxz.1,hxz.2.trans hb⟩,by constructor <;> linarith,
          Or.inr (Or.inr (Or.inr (hz.trans he)))⟩⟩

theorem horizontal_rectangle_frontiers {x₀ x₁ y₀ y₁ y₂ : ℝ}
    (hx : x₀ < x₁) (h01 : y₀ < y₁) (h12 : y₁ < y₂) :
    frontier (openRect x₀ x₁ y₀ y₁) ∩ frontier (openRect x₀ x₁ y₁ y₂) =
      segment ℝ (⟨x₀,y₁⟩ : ℂ) ⟨x₁,y₁⟩ := by
  ext z
  rw [mem_inter_iff,mem_frontier_openRect hx h01,mem_frontier_openRect hx h12,
    mem_horizontal_segment hx]
  constructor
  · rintro ⟨⟨hxz,hyz,-⟩,⟨-,hyz',-⟩⟩
    exact ⟨by linarith [hyz.2,hyz'.1],hxz⟩
  · rintro ⟨hz,hxz⟩
    exact ⟨⟨hxz,by rw [hz]; exact ⟨h01.le,le_rfl⟩,Or.inr (Or.inr (Or.inr hz))⟩,
      ⟨hxz,by rw [hz]; exact ⟨le_rfl,h12.le⟩,Or.inr (Or.inr (Or.inl hz))⟩⟩

theorem vertical_rectangle_frontiers {x₀ x₁ x₂ y₀ y₁ : ℝ}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (hy : y₀ < y₁) :
    frontier (openRect x₀ x₁ y₀ y₁) ∩ frontier (openRect x₁ x₂ y₀ y₁) =
      segment ℝ (⟨x₁,y₀⟩ : ℂ) ⟨x₁,y₁⟩ := by
  ext z
  rw [mem_inter_iff,mem_frontier_openRect h01 hy,mem_frontier_openRect h12 hy,
    mem_vertical_segment hy]
  constructor
  · rintro ⟨⟨hxz,hyz,-⟩,⟨hxz',-,-⟩⟩
    exact ⟨by linarith [hxz.2,hxz'.1],hyz⟩
  · rintro ⟨hz,hyz⟩
    exact ⟨⟨by rw [hz]; exact ⟨h01.le,le_rfl⟩,hyz,Or.inr (Or.inl hz)⟩,
      ⟨by rw [hz]; exact ⟨le_rfl,h12.le⟩,hyz,Or.inl hz⟩⟩

end CriticalFK.F06
