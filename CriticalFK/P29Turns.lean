import CriticalFK.P30RingEL

/-! Continuous logarithmic increments of nonvanishing loops. -/

noncomputable section
open Set Topology

namespace CriticalFK.P29
open S15

/-- The logarithm changes by `v` along this parametrized curve. -/
def HasTurn (γ : Time → ℂ) (v : ℂ) : Prop :=
  ∃ φ : Curve ℂ, (∀ t, Complex.exp (φ t) = γ t) ∧ φ 1 - φ 0 = v

theorem log_increment_eq {φ ψ : Curve ℂ}
    (h : ∀ t, Complex.exp (φ t) = Complex.exp (ψ t)) :
    φ 1 - φ 0 = ψ 1 - ψ 0 := by
  have hc := P30.const_exp (φ := φ - ψ) (fun s t => by
    have he : ∀ u, Complex.exp ((φ - ψ) u) = 1 := fun u => by
      change Complex.exp (φ u - ψ u) = 1
      rw [Complex.exp_sub, h u, div_self (Complex.exp_ne_zero _)]
    rw [he, he]) 1 0
  change φ 1 - ψ 1 = φ 0 - ψ 0 at hc
  linear_combination hc

theorem HasTurn.unique {γ : Time → ℂ} {v w : ℂ}
    (hv : HasTurn γ v) (hw : HasTurn γ w) : v = w := by
  obtain ⟨φ, hφ, rfl⟩ := hv
  obtain ⟨ψ, hψ, rfl⟩ := hw
  exact log_increment_eq fun t => (hφ t).trans (hψ t).symm

theorem HasTurn.ne_zero {γ : Time → ℂ} {v : ℂ} (h : HasTurn γ v) (t : Time) :
    γ t ≠ 0 := by
  obtain ⟨φ, hφ, -⟩ := h
  rw [← hφ]
  exact Complex.exp_ne_zero _

theorem hasTurn_const {c : ℂ} (hc : c ≠ 0) : HasTurn (fun _ => c) 0 := by
  exact ⟨ContinuousMap.const _ (Complex.log c), fun _ => Complex.exp_log hc, sub_self _⟩

theorem HasTurn.mul {γ η : Time → ℂ} {v w : ℂ}
    (hγ : HasTurn γ v) (hη : HasTurn η w) : HasTurn (fun t => γ t * η t) (v + w) := by
  obtain ⟨φ, hφ, rfl⟩ := hγ
  obtain ⟨ψ, hψ, rfl⟩ := hη
  refine ⟨φ + ψ, fun t => ?_, ?_⟩
  · change Complex.exp (φ t + ψ t) = _
    rw [Complex.exp_add, hφ, hψ]
  · change (φ 1 + ψ 1) - (φ 0 + ψ 0) = _
    ring

theorem HasTurn.div {γ η : Time → ℂ} {v w : ℂ}
    (hγ : HasTurn γ v) (hη : HasTurn η w) : HasTurn (fun t => γ t / η t) (v - w) := by
  obtain ⟨φ, hφ, rfl⟩ := hγ
  obtain ⟨ψ, hψ, rfl⟩ := hη
  refine ⟨φ - ψ, fun t => ?_, ?_⟩
  · change Complex.exp (φ t - ψ t) = _
    rw [Complex.exp_sub, hφ, hψ]
  · change (φ 1 - ψ 1) - (φ 0 - ψ 0) = _
    ring

/-- A nonvanishing homotopy of loops preserves the logarithmic increment. -/
theorem hasTurn_homotopy (H : C(Time × Time, ℂ))
    (hn : ∀ p, H p ≠ 0) (hl : ∀ s, H (s, 1) = H (s, 0)) (v : ℂ) :
    HasTurn (fun t => H (0, t)) v ↔ HasTurn (fun t => H (1, t)) v := by
  obtain ⟨F, hF⟩ := P30.exists_log_square H hn
  have per := P30.const_exp (φ := ⟨fun s => F (s, 1) - F (s, 0), by fun_prop⟩)
    (fun s t => by
      have he : ∀ u, Complex.exp (F (u, 1) - F (u, 0)) = 1 := fun u => by
        rw [Complex.exp_sub, hF, hF, hl, div_self (hn _)]
      exact (he s).trans (he t).symm) 0 1
  change F (0, 1) - F (0, 0) = F (1, 1) - F (1, 0) at per
  have h0 : HasTurn (fun t => H (0, t)) (F (0, 1) - F (0, 0)) :=
    ⟨⟨fun t => F (0, t), by fun_prop⟩, fun t => hF _, rfl⟩
  have h1 : HasTurn (fun t => H (1, t)) (F (1, 1) - F (1, 0)) :=
    ⟨⟨fun t => F (1, t), by fun_prop⟩, fun t => hF _, rfl⟩
  constructor
  · intro h
    rw [h.unique h0, per]
    exact h1
  · intro h
    rw [h.unique h1, ← per]
    exact h0

/-- The standard once-counterclockwise circle. -/
def unitLoop : Curve ℂ :=
  ⟨fun t => Complex.exp ((t : ℝ) * (2 * Real.pi * Complex.I)), by fun_prop⟩

theorem unitLoop_zero : unitLoop 0 = 1 := by simp [unitLoop]
theorem unitLoop_one : unitLoop 1 = 1 := by
  simpa [unitLoop] using Complex.exp_two_pi_mul_I
theorem norm_unitLoop (t : Time) : ‖unitLoop t‖ = 1 := by
  simp [unitLoop, Complex.norm_exp]

theorem unitLoop_hasTurn : HasTurn unitLoop (2 * Real.pi * Complex.I) := by
  refine ⟨⟨fun t => (t : ℝ) * (2 * Real.pi * Complex.I), by fun_prop⟩, fun _ => rfl, ?_⟩
  simp

end CriticalFK.P29
