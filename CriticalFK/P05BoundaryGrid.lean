import CriticalFK.P05CeilingGrid

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open LQGMetric SupTail DZZ DGo

namespace CriticalFK.P05.Boundary

def lineSegment (a R : ℝ) : Set ℂ :=
  (fun x : ℝ => (x : ℂ)) '' Icc a (a + R)

lemma isCompact_lineSegment (a R : ℝ) : IsCompact (lineSegment a R) :=
  isCompact_Icc.image Complex.continuous_ofReal

/-- The net has order inverse radius, and every centre stays on the segment.
This is the dimension-one input in the first-crossing union bound. -/
lemma segment_internal_net (a : ℝ) {R ρ : ℝ} (hR : 0 < R)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ m : ℕ, ∃ w : Fin m → ℂ,
      (m : ℝ) ≤ (2 * R + 1) * ρ⁻¹ ∧
      (∀ i, w i ∈ lineSegment a R) ∧
      ∀ x ∈ lineSegment a R, ∃ i, ‖x - w i‖ ≤ ρ := by
  let m : ℕ := ⌈2 * R / ρ⌉₊
  have hm : 0 < m := Nat.ceil_pos.2 (by positivity)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let w : Fin m → ℂ := fun i => ((a + i * (R / m) : ℝ) : ℂ)
  have hs : 0 < R / m := div_pos hR hmR
  have hsmall : 2 * (R / m) ≤ ρ := by
    have h := Nat.le_ceil (2 * R / ρ)
    change 2 * R / ρ ≤ (m : ℝ) at h
    rw [div_le_iff₀ hρ] at h
    rw [← mul_div_assoc, div_le_iff₀ hmR]
    nlinarith
  have hmle : (m : ℝ) ≤ (2 * R + 1) * ρ⁻¹ := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * R / ρ)).le
    change (m : ℝ) ≤ 2 * R / ρ + 1 at h
    have hrinv : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).2 hρ1
    rw [div_eq_mul_inv] at h
    nlinarith
  refine ⟨m, w, hmle, ?_, ?_⟩
  · intro i
    refine ⟨a + i * (R / m), ⟨?_, ?_⟩, rfl⟩
    · exact le_add_of_nonneg_right (by positivity)
    · have hi : (i : ℝ) ≤ m := by exact_mod_cast i.isLt.le
      have hmul := mul_le_mul_of_nonneg_right hi hs.le
      have he : (m : ℝ) * (R / m) = R := by field_simp
      rw [he] at hmul
      linarith
  · rintro _ ⟨x, hx, rfl⟩
    have hxbox : (x : ℂ) ∈ ferniqueBox (a : ℂ) R := by
      change (a ≤ x ∧ x ≤ a + R) ∧ (0 ≤ (0 : ℝ) ∧ 0 ≤ 0 + R)
      exact ⟨hx, le_rfl, by linarith⟩
    obtain ⟨k, l, hkl⟩ := exists_mem_subBox hR hm hxbox
    have hn := norm_sub_le_of_mem_ferniqueBox hkl (mem_ferniqueBox_self hs.le)
    have hre := (Complex.abs_re_le_norm _).trans hn
    refine ⟨k, ?_⟩
    have he : ‖(x : ℂ) - w k‖ ≤ 2 * (R / m) := by
      dsimp only [w]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      simpa using hre
    exact he.trans hsmall

end CriticalFK.P05.Boundary
