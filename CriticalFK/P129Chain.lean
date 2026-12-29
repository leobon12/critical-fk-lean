import CriticalFK.P129Sum
import CriticalFK.S06StatementsBoundary
import CriticalFK.S06StatementsEstimates

/-! P129: the fine part of the slab majorant on the grid event and the visit event. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P129
open CriticalFK.S04 CriticalFK.S06

/-- On the intersection of the grid event and the visit event the chain part is bounded. -/
theorem chain_bound {γ θ C A y : ℝ} {h : PlaneField} (hθ : 0 < deficit θ) (hA : 0 < A) (hC : 0 < C)
    (hb : h ∈ barrier y)
    (hg : ∀ z ∈ testInterval, ∀ n : ℕ, modelRatio γ θ h (n + 1) (mesh (n + 1) z) ≤
      ENNReal.ofReal (C * Real.exp (deficit θ * y) *
        Real.exp (-deficit θ * (X h (n + 1) z + y) / 3)))
    (hv : ∀ x ∈ testInterval, ∀ J : ℕ, 1 ≤ J →
      visitCount h x y J ≤ ENNReal.ofReal (A * ((J : ℝ) + 1) ^ 4)) :
    (⨆ (x : ℚ) (_ : (x : ℝ) ∈ Icc (-1/2 : ℝ) (1/2)) (N : ℕ),
      ∑ n ∈ Finset.range N, nodeRatio γ θ (modelProxy γ h) (modelBoundary γ h)
        (n + 1) (mesh (n + 1) x)) ≤
      ENNReal.ofReal (C * bandSum A (deficit θ / 3) * Real.exp (deficit θ * y)) := by
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun N => ?_
  have hx' : (x : ℝ) ∈ testInterval := hx
  have hen : (x : ℝ) ∈ enlargedInterval := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hpos : ∀ n : ℕ, 0 ≤ X h (n + 1) x + y := by
    intro n
    have := hb (n + 1 + 4) (by omega) x hen
    unfold X
    push_cast at this ⊢
    linarith
  have hs := sum_exp_le hA (c := deficit θ / 3) (by positivity) (fun n => X h (n + 1) x + y) hpos
    (fun J hJ => hv x hx' J hJ)
  calc _ ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal (C * Real.exp (deficit θ * y)) *
        ENNReal.ofReal (Real.exp (-(deficit θ / 3) * (X h (n + 1) x + y))) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine (hg x hx' n).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
        congr 2; ring
    _ ≤ ENNReal.ofReal (C * Real.exp (deficit θ * y)) *
        ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(deficit θ / 3) * (X h (n + 1) x + y))) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_right (ENNReal.sum_le_tsum _) _
    _ ≤ _ := by
        refine (mul_le_mul_right hs _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem deficit_pos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) : 0 < deficit θ := by
  have : 0 < xi0 := gamma0_spec.2.2.1
  exact mul_pos (by linarith [hθ.2]) this

end CriticalFK.P129
