import CriticalFK.P1943Ray

/-! P1943: jumps under `Follows`, and composition. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1943
open P1854 S07

/-- The jump of a path which goes on as another one, in other units. -/
theorem jump_move {v v' : CornerPath} {a : S07.Side} {r : ℝ} {t : ℝ≥0} (hr : 0 < r)
    (h : ∀ u, sidePath v' a (t + r.toNNReal * u) = r * sidePath v a u) {u : ℝ≥0} (hu : 0 < u) :
    sideJump v' a (t + r.toNNReal * u) = r * sideJump v a u := by
  have hb : 0 < r.toNNReal := Real.toNNReal_pos.2 hr
  have h1 : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  have hv : Tendsto (sidePath v a) (𝓝[<] u) (𝓝 (sideLeft v a u)) := (P164.coord_cadlag a v.2).tendsto_nhdsLT_leftLim u
  have hv' : Tendsto (sidePath v' a) (𝓝[<] (t + r.toNNReal * u)) (𝓝 (sideLeft v' a (t + r.toNNReal * u))) :=
    (P164.coord_cadlag a v'.2).tendsto_nhdsLT_leftLim _
  have hm : Tendsto (fun s => t + r.toNNReal * s) (𝓝[<] u) (𝓝[<] (t + r.toNNReal * u)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousWithinAt) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (add_lt_add_iff_left t).2 (mul_lt_mul_of_pos_left hs hb)
  have e : sideLeft v' a (t + r.toNNReal * u) = r * sideLeft v a u :=
    tendsto_nhds_unique (hv'.comp hm) ((hv.const_mul r).congr fun s => (h s).symm)
  unfold sideJump
  rw [h, e]; ring

section
variable {X : Type} {r : ℝ} {f f' : ℂ → X} {t : ℝ≥0} {b b' : CriticalBranch}

theorem isJump_move (F : Follows r f f' t b b') (hr : 0 < r) {u : ℝ≥0} {a : S07.Side} (h : IsJump (branchPath b) (u,a)) :
    IsJump (branchPath b') (t + r.toNNReal * u,a) := by
  have hb : 0 < r.toNNReal := Real.toNNReal_pos.2 hr
  refine ⟨add_pos_of_nonneg_of_pos zero_le (mul_pos hb h.1), ?_, ?_⟩
  · show ((t + r.toNNReal * u : ℝ≥0) : ℝ≥0∞) < _
    rw [F.life, ENNReal.coe_add, ENNReal.coe_mul]
    exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).2
      ((ENNReal.mul_lt_mul_iff_right (by exact_mod_cast hb.ne') ENNReal.coe_ne_top).2 h.2.1)
  · show sideJump (branchPath b') a (t + r.toNNReal * u) ≠ 0
    rw [jump_move hr (F.sides a) h.1]
    exact mul_ne_zero hr.ne' h.2.2

/-- Composition: b₀ is followed by b from the start, in other units, and b by b' from the time t. -/
theorem follows_comp {b₀ : CriticalBranch} {r₁ : ℝ} {f₁ : ℂ → ℂ} {g : ℂ → X} (F : Follows r f f' t b b') (hr : 0 < r) (hr₁ : 0 < r₁)
    (G : Follows r₁ f₁ id 0 b₀ b)
    (ht : ∀ u a, IsJump (branchPath b₀) (u,a) → g (b₀.exploration.geometry.trunk u) = f (f₁ (b₀.exploration.geometry.trunk u)))
    (hp : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = f (f₁ z)) : Follows (r * r₁) g f' t b₀ b' := by
  have e : ∀ u : ℝ≥0, t + r.toNNReal * (0 + r₁.toNNReal * u) = t + (r * r₁).toNNReal * u := fun u => by
    rw [Real.toNNReal_mul hr.le, zero_add, mul_assoc]
  refine ⟨?_, fun a u => ?_, fun u a hj => ?_, fun u a c hj hc => ?_⟩
  · rw [F.life, G.life, ENNReal.ofReal_mul hr.le, ENNReal.coe_zero, zero_add, mul_assoc]
  · rw [← e, F.sides, G.sides]; ring
  · have h1 := isJump_move G hr₁ hj
    rw [← e]
    refine (F.trunk _ a h1).trans ?_
    rw [ht u a hj, ← G.trunk u a hj]; rfl
  · have h1 := isJump_move G hr₁ hj
    obtain ⟨c₁, a1, a2, a3, a4⟩ := G.parts u a c hj hc
    obtain ⟨c₂, b1, b2, b3, b4⟩ := F.parts _ a c₁ h1 a1
    refine ⟨c₂, by rw [← e]; exact b1, a2, b3, ?_⟩
    rw [b4, ← image_id (c₁.chart '' Metric.ball 0 1), a4, image_image]
    exact image_congr fun z hz => (hp z (a2 hz)).symm
end

end CriticalFK.P1943
