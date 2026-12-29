import CriticalFK.F06Grid
import CriticalFK.F06AxisSegments

/-! # Incidences of the concrete straight target grid -/

namespace CriticalFK.F06.Grid

open Set Function

theorem mem_horizontal {n : ℕ} (a : ℝ) {h : ℝ} (hh : 0 < h)
    (i : Fin n) (j : Fin (n + 1)) (z : ℂ) :
    z ∈ edgeSet a h (.inl (i, j)) ↔
      z.im = a + h * (j : ℕ) ∧ a + h * (i : ℕ) ≤ z.re ∧
        z.re ≤ a + h * ((i : ℕ) + 1) := by
  simp only [edgeSet, point, source, target, Fin.val_castSucc, Fin.val_succ,
    Nat.cast_add, Nat.cast_one]
  apply mem_horizontal_segment
  change a + h * (i : ℕ) < a + h * ((i : ℕ) + 1)
  linarith

theorem mem_vertical {n : ℕ} (a : ℝ) {h : ℝ} (hh : 0 < h)
    (i : Fin (n + 1)) (j : Fin n) (z : ℂ) :
    z ∈ edgeSet a h (.inr (i, j)) ↔
      z.re = a + h * (i : ℕ) ∧ a + h * (j : ℕ) ≤ z.im ∧
        z.im ≤ a + h * ((j : ℕ) + 1) := by
  simp only [edgeSet, point, source, target, Fin.val_castSucc, Fin.val_succ,
    Nat.cast_add, Nat.cast_one]
  apply mem_vertical_segment
  change a + h * (j : ℕ) < a + h * ((j : ℕ) + 1)
  linarith

theorem vertex_mem_edge {n : ℕ} (a : ℝ) {h : ℝ} (hh : 0 < h)
    (e : Edge n) (v : Vertex n) :
    point a h v ∈ edgeSet a h e ↔ v = source e ∨ v = target e := by
  constructor
  · intro hv
    rcases e with ⟨i, j⟩ | ⟨i, j⟩
    · obtain ⟨hy, hlo, hhi⟩ := (mem_horizontal a hh i j _).1 hv
      change a + h * (v.2 : ℕ) = a + h * (j : ℕ) at hy
      have hv2 : v.2 = j := by
        apply Fin.ext
        exact_mod_cast (mul_left_cancel₀ hh.ne' (add_left_cancel hy))
      change a + h * (i : ℕ) ≤ a + h * (v.1 : ℕ) at hlo
      change a + h * (v.1 : ℕ) ≤ a + h * ((i : ℕ) + 1) at hhi
      have hl : (i : ℕ) ≤ (v.1 : ℕ) := by exact_mod_cast ((mul_le_mul_iff_right₀ hh).1 (by linarith : h * (i : ℕ) ≤ h * (v.1 : ℕ)))
      have hu : (v.1 : ℕ) ≤ (i : ℕ) + 1 := by exact_mod_cast ((mul_le_mul_iff_right₀ hh).1 (by linarith : h * (v.1 : ℕ) ≤ h * ((i : ℕ) + 1)))
      have hcases : (v.1 : ℕ) = i ∨ (v.1 : ℕ) = (i : ℕ) + 1 := by omega
      rcases hcases with hv1 | hv1
      · exact Or.inl (Prod.ext (Fin.ext hv1) hv2)
      · exact Or.inr (Prod.ext (Fin.ext hv1) hv2)
    · obtain ⟨hx, hlo, hhi⟩ := (mem_vertical a hh i j _).1 hv
      change a + h * (v.1 : ℕ) = a + h * (i : ℕ) at hx
      have hv1 : v.1 = i := by
        apply Fin.ext
        exact_mod_cast (mul_left_cancel₀ hh.ne' (add_left_cancel hx))
      change a + h * (j : ℕ) ≤ a + h * (v.2 : ℕ) at hlo
      change a + h * (v.2 : ℕ) ≤ a + h * ((j : ℕ) + 1) at hhi
      have hl : (j : ℕ) ≤ (v.2 : ℕ) := by exact_mod_cast ((mul_le_mul_iff_right₀ hh).1 (by linarith : h * (j : ℕ) ≤ h * (v.2 : ℕ)))
      have hu : (v.2 : ℕ) ≤ (j : ℕ) + 1 := by exact_mod_cast ((mul_le_mul_iff_right₀ hh).1 (by linarith : h * (v.2 : ℕ) ≤ h * ((j : ℕ) + 1)))
      have hcases : (v.2 : ℕ) = j ∨ (v.2 : ℕ) = (j : ℕ) + 1 := by omega
      rcases hcases with hv2 | hv2
      · exact Or.inl (Prod.ext hv1 (Fin.ext hv2))
      · exact Or.inr (Prod.ext hv1 (Fin.ext hv2))
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

end CriticalFK.F06.Grid
