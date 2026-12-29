import CriticalFK.P29Turns

noncomputable section
open Set Topology

namespace CriticalFK.P29
open S15

theorem HasTurn.continuous {γ : Time → ℂ} {v : ℂ} (h : HasTurn γ v) : Continuous γ := by
  obtain ⟨φ, hφ, -⟩ := h
  exact (Complex.continuous_exp.comp φ.continuous).congr hφ

/-- A perturbation smaller than the distance from zero preserves the turn. -/
theorem hasTurn_perturb (γ η : Curve ℂ) (hγ : γ 1 = γ 0) (hη : η 1 = η 0)
    (hsmall : ∀ t, ‖η t - γ t‖ < ‖γ t‖) (v : ℂ) : HasTurn γ v ↔ HasTurn η v := by
  let H : C(Time × Time, ℂ) :=
    ⟨fun p => γ p.2 + (p.1 : ℝ) • (η p.2 - γ p.2), by fun_prop⟩
  have hn : ∀ p, H p ≠ 0 := by
    rintro ⟨s, t⟩ he
    have he' : γ t = -((s : ℝ) • (η t - γ t)) := eq_neg_of_add_eq_zero_left he
    have hb : ‖(s : ℝ) • (η t - γ t)‖ ≤ ‖η t - γ t‖ := by
      rw [norm_smul, Real.norm_of_nonneg s.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) s.2.2
    have heN := congrArg norm he'
    rw [norm_neg] at heN
    exact (not_lt_of_ge (heN.le.trans hb)) (hsmall t)
  have hl : ∀ s, H (s, 1) = H (s, 0) := fun s => by
    change γ 1 + _ • (η 1 - γ 1) = γ 0 + _ • (η 0 - γ 0)
    rw [hγ, hη]
  simpa [H] using hasTurn_homotopy H hn hl v

theorem hasTurn_near_const (γ : Curve ℂ) (hγ : γ 1 = γ 0) {c : ℂ}
    (hs : ∀ t, ‖γ t - c‖ < ‖c‖) : HasTurn γ 0 := by
  have hc : c ≠ 0 := by
    intro he
    exact (not_lt_of_ge (norm_nonneg _)) (by simpa [he] using hs 0)
  exact (hasTurn_perturb (ContinuousMap.const _ c) γ rfl hγ hs 0).mp (hasTurn_const hc)

theorem conj_unitLoop_hasTurn :
    HasTurn (fun t => starRingEnd ℂ (unitLoop t)) (-(2 * Real.pi * Complex.I)) := by
  refine ⟨⟨fun t => starRingEnd ℂ ((t : ℝ) * (2 * Real.pi * Complex.I)), by fun_prop⟩,
    fun t => ?_, ?_⟩
  · exact Complex.exp_conj _
  · simp
    exact map_ofNat (starRingEnd ℂ) 2

end CriticalFK.P29
