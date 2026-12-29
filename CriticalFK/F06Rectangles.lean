import CriticalFK.F06AxisSegments
import CriticalFK.F06ConvexFaces

/-! # Planar rectangles, their closures, and their four boundary segments -/

namespace CriticalFK.F06

open Set Metric Topology MoT.Top.Moore

def openRect (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo x₀ x₁ ∧ z.im ∈ Ioo y₀ y₁}

def closedRect (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc x₀ x₁ ∧ z.im ∈ Icc y₀ y₁}

theorem isOpen_openRect (x₀ x₁ y₀ y₁ : ℝ) : IsOpen (openRect x₀ x₁ y₀ y₁) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

theorem isCompact_closedRect (x₀ x₁ y₀ y₁ : ℝ) : IsCompact (closedRect x₀ x₁ y₀ y₁) :=
  Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

theorem closure_openRect {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    closure (openRect x₀ x₁ y₀ y₁) = closedRect x₀ x₁ y₀ y₁ := by
  change closure (Complex.equivRealProdCLM.toHomeomorph ⁻¹'
    (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁)) = _
  rw [← Homeomorph.preimage_closure, closure_prod_eq, closure_Ioo hx.ne, closure_Ioo hy.ne]
  rfl

theorem convex_openRect (x₀ x₁ y₀ y₁ : ℝ) : Convex ℝ (openRect x₀ x₁ y₀ y₁) :=
  ((convex_Ioo x₀ x₁).linear_preimage Complex.reLm).inter
    ((convex_Ioo y₀ y₁).linear_preimage Complex.imLm)

theorem nonempty_openRect {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    (openRect x₀ x₁ y₀ y₁).Nonempty := by
  exact ⟨⟨(x₀+x₁)/2, (y₀+y₁)/2⟩, ⟨by dsimp; constructor <;> linarith,
    by dsimp; constructor <;> linarith⟩⟩

theorem isFace_openRect {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    IsFace (openRect x₀ x₁ y₀ y₁) := by
  have hb : Bornology.IsBounded (openRect x₀ x₁ y₀ y₁) :=
    (isCompact_closedRect x₀ x₁ y₀ y₁).isBounded.subset
      (fun _ h => ⟨⟨h.1.1.le,h.1.2.le⟩,⟨h.2.1.le,h.2.2.le⟩⟩)
  simpa only [image_id] using isFace_embedded_convex (ψ := id) IsOpenEmbedding.id
    (isOpen_openRect x₀ x₁ y₀ y₁) (convex_openRect x₀ x₁ y₀ y₁) hb
    (nonempty_openRect hx hy)

theorem mem_frontier_openRect {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) (z : ℂ) :
    z ∈ frontier (openRect x₀ x₁ y₀ y₁) ↔
      (x₀ ≤ z.re ∧ z.re ≤ x₁) ∧ (y₀ ≤ z.im ∧ z.im ≤ y₁) ∧
      (z.re = x₀ ∨ z.re = x₁ ∨ z.im = y₀ ∨ z.im = y₁) := by
  rw [(isOpen_openRect x₀ x₁ y₀ y₁).frontier_eq, closure_openRect hx hy]
  change ((x₀ ≤ z.re ∧ z.re ≤ x₁) ∧ (y₀ ≤ z.im ∧ z.im ≤ y₁)) ∧
    ¬ ((x₀ < z.re ∧ z.re < x₁) ∧ (y₀ < z.im ∧ z.im < y₁)) ↔ _
  constructor
  · rintro ⟨⟨hxz,hyz⟩,hn⟩
    refine ⟨hxz,hyz,?_⟩
    by_contra h
    push Not at h
    exact hn ⟨⟨lt_of_le_of_ne hxz.1 h.1.symm, lt_of_le_of_ne hxz.2 h.2.1⟩,
      ⟨lt_of_le_of_ne hyz.1 h.2.2.1.symm, lt_of_le_of_ne hyz.2 h.2.2.2⟩⟩
  · rintro ⟨hxz,hyz,hbd⟩
    refine ⟨⟨hxz,hyz⟩,?_⟩
    rintro ⟨hxz',hyz'⟩
    rcases hbd with h | h | h | h <;> linarith

theorem frontier_openRect_segments {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    frontier (openRect x₀ x₁ y₀ y₁) =
      segment ℝ (⟨x₀,y₀⟩ : ℂ) ⟨x₁,y₀⟩ ∪
      (segment ℝ (⟨x₀,y₁⟩ : ℂ) ⟨x₁,y₁⟩ ∪
      (segment ℝ (⟨x₀,y₀⟩ : ℂ) ⟨x₀,y₁⟩ ∪
      segment ℝ (⟨x₁,y₀⟩ : ℂ) ⟨x₁,y₁⟩)) := by
  ext z
  simp only [mem_frontier_openRect hx hy, mem_union, mem_horizontal_segment hx,
    mem_vertical_segment hy]
  constructor
  · rintro ⟨hxz,hyz,h | h | h | h⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h,hyz⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,hyz⟩))
    · exact Or.inl ⟨h,hxz⟩
    · exact Or.inr (Or.inl ⟨h,hxz⟩)
  · rintro (⟨h,hxz⟩ | ⟨h,hxz⟩ | ⟨h,hyz⟩ | ⟨h,hyz⟩)
    · exact ⟨hxz, by rw [h]; exact ⟨le_rfl,hy.le⟩, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨hxz, by rw [h]; exact ⟨hy.le,le_rfl⟩, Or.inr (Or.inr (Or.inr h))⟩
    · exact ⟨by rw [h]; exact ⟨le_rfl,hx.le⟩, hyz, Or.inl h⟩
    · exact ⟨by rw [h]; exact ⟨hx.le,le_rfl⟩, hyz, Or.inr (Or.inl h)⟩

end CriticalFK.F06
