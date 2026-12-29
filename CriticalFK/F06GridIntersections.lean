import CriticalFK.F06GridGeometry

/-! # Distinct target-grid edges meet only at grid vertices -/

namespace CriticalFK.F06.Grid

open Set Function

theorem interval_touch {i j : ℕ} {a h x : ℝ} (hh : 0 < h) (hij : i < j)
    (hi : x ≤ a + h * (i + 1)) (hj : a + h * j ≤ x) : x = a + h * (i + 1) := by
  have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hij)
  have hm := mul_le_mul_of_nonneg_left hle hh.le
  linarith

theorem edge_inter_vertices {n : ℕ} (a : ℝ) {h : ℝ} (hh : 0 < h)
    {e f : Edge n} (hef : e ≠ f) :
    edgeSet a h e ∩ edgeSet a h f ⊆ range (point (n := n) a h) := by
  intro z hz
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> rcases f with ⟨k, l⟩ | ⟨k, l⟩
  · obtain ⟨hy, hi0, hi1⟩ := (mem_horizontal a hh i j z).1 hz.1
    obtain ⟨hy', hk0, hk1⟩ := (mem_horizontal a hh k l z).1 hz.2
    have hjl : j = l := by
      apply Fin.ext
      exact_mod_cast (mul_left_cancel₀ hh.ne' (add_left_cancel (hy.symm.trans hy')))
    have hik : i ≠ k := by
      intro hik
      exact hef (by rw [hik, hjl])
    have hik' : (i : ℕ) ≠ (k : ℕ) := fun he => hik (Fin.ext he)
    rcases lt_or_gt_of_ne hik' with hik | hki
    · refine ⟨(i.succ, j), ?_⟩
      apply Complex.ext
      · simpa [point] using (interval_touch hh hik (by simpa using hi1) hk0).symm
      · exact hy.symm
    · refine ⟨(k.succ, l), ?_⟩
      apply Complex.ext
      · simpa [point] using (interval_touch hh hki (by simpa using hk1) hi0).symm
      · exact hy'.symm
  · obtain ⟨hy, -, -⟩ := (mem_horizontal a hh i j z).1 hz.1
    obtain ⟨hx, -, -⟩ := (mem_vertical a hh k l z).1 hz.2
    exact ⟨(k, j), Complex.ext hx.symm hy.symm⟩
  · obtain ⟨hx, -, -⟩ := (mem_vertical a hh i j z).1 hz.1
    obtain ⟨hy, -, -⟩ := (mem_horizontal a hh k l z).1 hz.2
    exact ⟨(i, l), Complex.ext hx.symm hy.symm⟩
  · obtain ⟨hx, hj0, hj1⟩ := (mem_vertical a hh i j z).1 hz.1
    obtain ⟨hx', hl0, hl1⟩ := (mem_vertical a hh k l z).1 hz.2
    have hik : i = k := by
      apply Fin.ext
      exact_mod_cast (mul_left_cancel₀ hh.ne' (add_left_cancel (hx.symm.trans hx')))
    have hjl : j ≠ l := by
      intro hjl
      exact hef (by rw [hik, hjl])
    have hjl' : (j : ℕ) ≠ (l : ℕ) := fun he => hjl (Fin.ext he)
    rcases lt_or_gt_of_ne hjl' with hjl | hlj
    · refine ⟨(i, j.succ), ?_⟩
      apply Complex.ext
      · exact hx.symm
      · simpa [point] using (interval_touch hh hjl (by simpa using hj1) hl0).symm
    · refine ⟨(k, l.succ), ?_⟩
      apply Complex.ext
      · exact hx'.symm
      · simpa [point] using (interval_touch hh hlj (by simpa using hl1) hj0).symm

end CriticalFK.F06.Grid
