import MoT.TopMoore
import Mathlib.Analysis.Convex.Segment

/-! # Straight planar edges as embedded arcs -/

namespace CriticalFK.F06

open Set MoT.Top.Moore
open scoped unitInterval

theorem isArc_segment {p q : ℂ} (hpq : p ≠ q) : IsArc (segment ℝ p q) p q := by
  refine ⟨fun t : I => p + (t : ℝ) • (q - p), by fun_prop, ?_, by simp, by simp, ?_⟩
  · intro s t he
    exact Subtype.ext (smul_left_injective ℝ (sub_ne_zero.2 hpq.symm) (add_left_cancel he))
  · rw [segment_eq_image']
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(t : ℝ), t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩

end CriticalFK.F06
