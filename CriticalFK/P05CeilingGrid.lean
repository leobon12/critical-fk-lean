import LQGMetric.Papers.DGo.CouplingTail

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open LQGMetric SupTail DZZ DGo

namespace CriticalFK.P05

/-- A square has an internal net whose cardinality has the two-dimensional
scale growth. The centres stay in the square for the first-crossing argument. -/
lemma square_internal_net {a : ℂ} {R ρ : ℝ} (hR : 0 < R)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ m : ℕ, ∃ w : Fin m × Fin m → ℂ,
      (m : ℝ) ^ 2 ≤ (2 * R + 1) ^ 2 * ρ⁻¹ ^ 2 ∧
      (∀ i, w i ∈ ferniqueBox a R) ∧
      ∀ x ∈ ferniqueBox a R, ∃ i, ‖x - w i‖ ≤ ρ := by
  let m : ℕ := ⌈2 * R / ρ⌉₊
  have hm : 0 < m := Nat.ceil_pos.2 (by positivity)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let w : Fin m × Fin m → ℂ := fun i =>
    a + ⟨i.1 * (R / m), i.2 * (R / m)⟩
  have hs : 0 < R / m := div_pos hR hmR
  have hsmall : 2 * (R / m) ≤ ρ := by
    have h := Nat.le_ceil (2 * R / ρ)
    change 2 * R / ρ ≤ (m : ℝ) at h
    rw [div_le_iff₀ hρ] at h
    rw [← mul_div_assoc, div_le_iff₀ hmR]
    nlinarith
  have hsub : ∀ i : Fin m × Fin m,
      ferniqueBox (w i) (R / m) ⊆ ferniqueBox a R :=
    fun i => subBox_subset hR i.1 i.2
  have hmle : (m : ℝ) ≤ (2 * R + 1) * ρ⁻¹ := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * R / ρ)).le
    change (m : ℝ) ≤ 2 * R / ρ + 1 at h
    have hrinv : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).2 hρ1
    rw [div_eq_mul_inv] at h
    nlinarith
  refine ⟨m, w, ?_, fun i => hsub i (mem_ferniqueBox_self hs.le), ?_⟩
  · calc (m : ℝ) ^ 2 ≤ ((2 * R + 1) * ρ⁻¹) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hmle _
      _ = _ := mul_pow _ _ _
  · intro x hx
    obtain ⟨k, l, hkl⟩ := exists_mem_subBox hR hm hx
    exact ⟨(k, l), (norm_sub_le_of_mem_ferniqueBox hkl
      (mem_ferniqueBox_self hs.le)).trans hsmall⟩

end CriticalFK.P05
